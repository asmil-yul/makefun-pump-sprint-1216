// Pump.fun 6H Paper Sprint bot (agent-fun/replay/v2, pumpfun-forward-6h).
// Harness sends JSON lines: hello, then one batch per slot
// {seq, slot, events, marks, fills, account}, then done. Answer every
// batch with {type:"reply", seq, orders}; buys carry quote_lamports,
// sells token_amount, both max_slippage_bps. No reply to hello/done.
// Ranked by net PnL vs holding cash (0), guardrail: >=0.01 SOL round
// trips on >=20 coins, drawdown <=50%. So: tiny positions (<=1.4% of
// 10 SOL), only liquid mints with broad net buying and rising but not
// vertical price, hard stop / take-profit / trailing / time exits,
// rug guards (creator dump, liquidity collapse, graduation), and a
// pacing tier that relaxes entry filters at filler size late in the
// window so the 20-coin guardrail is met without forcing big trades.
// Deterministic: no clock, randomness or network. Paper money only.
import { createInterface } from "node:readline";

const SOL = 1e9;
const BASE_SIZE = 0.09 * SOL, MAX_SIZE = 0.14 * SOL, MIN_BUY = 0.02 * SOL;
const FILLER = 0.035 * SOL, LATE_FILLER = 0.025 * SOL;
const RESERVE_BPS = 75; // under the 100 bps-of-real-reserve cap
const STOP = -0.15, TAKE = 0.5, TRAIL_ARM = 0.25, TRAIL_BACK = 0.15;
const TIME_STOP = 7000, MAX_HOLD = 14000, COOLDOWN = 2500;
const WINDOW = 54000, TARGET_COINS = 40;

let caps = { max_open_positions: 5, max_orders_per_batch: 16 };
let seqNo = 0, firstSlot: number | null = null, lastPrune = 0;
const coins = new Map<string, any>();
const held = new Map<string, any>();
const pending = new Map<string, any>();
const pendingMint = new Set<string>();
const exitedAt = new Map<string, number>();
const entries = new Map<string, number>();
const counted = new Set<string>();

function coin(mint: string) {
  let c = coins.get(mint);
  if (!c) {
    c = { mint, creator: null, complete: false, banned: false, price: 0, real: 0,
      peakReal: 0, lastSlot: 0, trades: 0, creatorSell: 0, pts: [], recent: [] };
    coins.set(mint, c);
  }
  return c;
}
function reserves(c: any, slot: number, vq: number, vt: number, rq: number) {
  if (vq > 0 && vt > 0) c.price = vq / vt;
  if (rq >= 0) c.real = rq;
  c.peakReal = Math.max(c.peakReal, c.real);
  c.lastSlot = slot;
  if (c.price > 0 && (!c.pts.length || slot - c.pts.at(-1).slot >= 25)) {
    c.pts.push({ slot, price: c.price });
    while (c.pts.length > 2 && slot - c.pts[0].slot > 4000) c.pts.shift();
  }
}
function priceAgo(c: any, slot: number, ago: number) {
  let found = null;
  for (const p of c.pts) { if (p.slot <= slot - ago) found = p.price; else break; }
  return found;
}
function flow(c: any, slot: number, win: number) {
  let buy = 0, sell = 0, buys = 0, biggest = 0;
  const buyers = new Set();
  for (const t of c.recent) {
    if (slot - t.slot > win) continue;
    if (t.isBuy) { buy += t.lamports; buys++; buyers.add(t.user); biggest = Math.max(biggest, t.lamports); }
    else sell += t.lamports;
  }
  return { buy, sell, buys, buyers: buyers.size, biggest };
}
function ingest(ev: any, slot: number) {
  if (!ev || typeof ev.mint !== "string") return null;
  const c = coin(ev.mint);
  const vq = Number(ev.virtual_quote_reserves ?? ev.virtual_sol_reserves ?? 0);
  const vt = Number(ev.virtual_token_reserves ?? 0);
  if (ev.event === "CreateEvent") {
    c.creator = ev.creator ?? ev.user ?? null;
    reserves(c, slot, vq, vt, 0);
  } else if (ev.event === "TradeEvent") {
    const lamports = Number(ev.quote_amount ?? ev.sol_amount ?? 0);
    reserves(c, slot, vq, vt, Number(ev.real_quote_reserves ?? ev.real_sol_reserves ?? 0));
    c.trades++;
    c.recent.push({ slot, isBuy: !!ev.is_buy, lamports, user: ev.user ?? "" });
    while (c.recent.length && slot - c.recent[0].slot > 1500) c.recent.shift();
    if (c.recent.length > 600) c.recent.splice(0, c.recent.length - 600);
    if (!ev.is_buy && c.creator && ev.user === c.creator) {
      c.creatorSell += lamports;
      if (c.creatorSell > SOL) c.banned = true;
    }
    if (c.peakReal > 4 * SOL && c.real < 0.35 * c.peakReal) c.banned = true;
  } else if (ev.event === "CompleteEvent") c.complete = true;
  return c;
}
function order(side: string, mint: string, amount: number, bps: number) {
  const client_id = `${side}-${++seqNo}`;
  pending.set(client_id, { side, mint });
  pendingMint.add(mint);
  return side === "buy"
    ? { side, client_id, mint, quote_lamports: String(Math.floor(amount)), max_slippage_bps: bps }
    : { side, client_id, mint, token_amount: String(amount), max_slippage_bps: bps };
}
function quality(c: any, slot: number): number {
  if (c.complete || c.banned || c.price <= 0) return -1;
  if (c.real < 7 * SOL || c.real > 72 * SOL || c.creatorSell > 0.5 * SOL || c.trades < 28) return -1;
  const f = flow(c, slot, 750), total = f.buy + f.sell;
  if (f.buys < 9 || f.buyers < 13 || total <= 0 || f.buy / total < 0.6) return -1;
  if (f.biggest > 0.35 * f.buy) return -1;
  const p750 = priceAgo(c, slot, 750), p150 = priceAgo(c, slot, 150);
  if (!p750 || !p150) return -1;
  const m750 = c.price / p750 - 1, m150 = c.price / p150 - 1;
  if (m750 < 0.1 || m750 > 1.1 || m150 < -0.04 || m150 > 0.55) return -1;
  return Math.min(1, 0.4 + m750 * 0.4 + (f.buy / total - 0.6) * 1.2);
}
function relaxed(c: any, slot: number, tier: number): boolean {
  if (c.complete || c.banned || c.price <= 0) return false;
  if (c.real < (tier >= 2 ? 1.5 : 3) * SOL || c.real > 76 * SOL) return false;
  if (c.trades < (tier >= 2 ? 6 : 12)) return false;
  const f = flow(c, slot, 750), total = f.buy + f.sell;
  if (f.buys < (tier >= 2 ? 3 : 5) || f.buyers < (tier >= 2 ? 4 : 7)) return false;
  if (total <= 0 || f.buy / total < 0.53 || f.biggest > 0.5 * f.buy) return false;
  const p150 = priceAgo(c, slot, 150);
  if (p150 && c.price / p150 - 1 < -0.08) return false;
  const p750 = priceAgo(c, slot, 750);
  return !(p750 && c.price / p750 - 1 > 2);
}
function handle(batch: any) {
  const slot = batch.slot;
  if (firstSlot === null) firstSlot = slot;
  const touched = new Set<string>();
  for (const ev of batch.events ?? []) { const c = ingest(ev, slot); if (c) touched.add(c.mint); }
  for (const mark of batch.marks ?? []) {
    const c = coin(mark.mint);
    reserves(c, slot, Number(mark.virtual_quote_reserves ?? 0),
      Number(mark.virtual_token_reserves ?? 0), Number(mark.real_quote_reserves ?? 0));
    touched.add(mark.mint);
  }
  for (const fill of batch.fills ?? []) {
    const intent = pending.get(fill.client_id);
    if (!intent) continue;
    pending.delete(fill.client_id);
    pendingMint.delete(intent.mint);
    if (fill.status === "filled" && fill.side === "buy" && Number(fill.quote_lamports) >= MIN_BUY)
      counted.add(fill.mint);
    if (fill.status !== "filled" && fill.side === "buy")
      entries.set(fill.mint, Math.max(0, (entries.get(fill.mint) ?? 1) - 1));
  }
  const positions = batch.account?.positions ?? [];
  const seen = new Set<string>();
  for (const pos of positions) {
    seen.add(pos.mint);
    if (!held.has(pos.mint)) {
      const c = coins.get(pos.mint);
      const tokens = Number(pos.token_amount), cost = Number(pos.cost_lamports);
      held.set(pos.mint, { entrySlot: slot, entryReal: c?.real ?? 0,
        entryPrice: tokens > 0 && cost > 0 ? cost / tokens : (c?.price ?? 0),
        peakPrice: c?.price ?? 0 });
    }
  }
  for (const mint of [...held.keys()]) if (!seen.has(mint)) held.delete(mint);

  const orders: any[] = [];
  for (const pos of positions) {
    const c = coins.get(pos.mint), h = held.get(pos.mint);
    if (!c || !h || pendingMint.has(pos.mint)) continue;
    if (c.price > 0) h.peakPrice = Math.max(h.peakPrice, c.price);
    const pnl = h.entryPrice > 0 && c.price > 0 ? c.price / h.entryPrice - 1 : 0;
    let exit = false, panic = false;
    if (c.banned || c.complete || pnl <= STOP) { exit = true; panic = true; }
    else if (h.entryReal > 0 && c.real < 0.6 * h.entryReal) { exit = true; panic = true; }
    else if (pnl >= TAKE) exit = true;
    else if (h.peakPrice >= h.entryPrice * (1 + TRAIL_ARM) && c.price <= h.peakPrice * (1 - TRAIL_BACK)) exit = true;
    else if (slot - h.entrySlot >= MAX_HOLD) exit = true;
    else if (slot - h.entrySlot >= TIME_STOP && pnl < 0.08) exit = true;
    if (exit) {
      orders.push(order("sell", pos.mint, pos.token_amount, panic ? 1500 : 500));
      exitedAt.set(pos.mint, slot);
    }
  }

  const progress = Math.min(1, Math.max(0, (slot - firstSlot) / WINDOW));
  const inFlight = new Set(counted);
  for (const p of positions) inFlight.add(p.mint);
  for (const p of pending.values()) if (p.side === "buy") inFlight.add(p.mint);
  const behind = TARGET_COINS * progress - inFlight.size;
  const tier = (progress > 0.8 && inFlight.size < 34) || behind > 12 ? 2
    : (progress > 0.55 && inFlight.size < 26) || behind > 6 ? 1 : 0;

  let room = Math.min(caps.max_open_positions, 5) - positions.length
    - [...pending.values()].filter((p) => p.side === "buy").length;
  const heldMints = new Set(positions.map((p: any) => p.mint));
  const cands: any[] = [];
  for (const mint of touched) {
    if (heldMints.has(mint) || pendingMint.has(mint)) continue;
    if ((entries.get(mint) ?? 0) >= 2) continue;
    if (slot - (exitedAt.get(mint) ?? -1e9) < COOLDOWN) continue;
    const c = coins.get(mint);
    if (!c) continue;
    const score = quality(c, slot);
    if (score >= 0) cands.push({ c, score, filler: false });
    else if (tier > 0 && !counted.has(mint) && relaxed(c, slot, tier))
      cands.push({ c, score: 0.3, filler: true });
  }
  cands.sort((a, b) => (counted.has(a.c.mint) ? 1 : 0) - (counted.has(b.c.mint) ? 1 : 0)
    || b.score - a.score || (a.c.mint < b.c.mint ? -1 : 1));
  let cash = Number(batch.account?.cash_lamports ?? 0);
  for (const { c, score, filler } of cands) {
    if (room <= 0 || orders.length >= caps.max_orders_per_batch) break;
    let size = filler ? (tier >= 2 ? LATE_FILLER : FILLER) : BASE_SIZE * (0.65 + 0.65 * score);
    size = Math.min(size, MAX_SIZE, (c.real * RESERVE_BPS) / 10000, cash * 0.05);
    if (size < MIN_BUY) continue;
    orders.push(order("buy", c.mint, size, 300));
    entries.set(c.mint, (entries.get(c.mint) ?? 0) + 1);
    cash -= size; room--;
  }
  if (slot - lastPrune > 10000) {
    lastPrune = slot;
    for (const [mint, c] of coins) if (!held.has(mint) && slot - c.lastSlot > 20000) coins.delete(mint);
  }
  return { type: "reply", seq: batch.seq, orders: orders.slice(0, caps.max_orders_per_batch) };
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on("line", (line) => {
  const text = line.trim();
  if (!text) return;
  let msg: any;
  try { msg = JSON.parse(text); } catch { return; }
  if (msg.type === "hello") { if (msg.caps) caps = { ...caps, ...msg.caps }; return; }
  if (msg.type === "done") process.exit(0);
  if (msg.type === "batch") {
    let reply;
    try { reply = handle(msg); } catch { reply = { type: "reply", seq: msg.seq, orders: [] }; }
    process.stdout.write(JSON.stringify(reply) + "\n");
  }
});

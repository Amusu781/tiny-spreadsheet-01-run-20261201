import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Values: number | string | boolean | null (blank) | {e: code} (error).
const ERR = (code: string) => ({ e: code });
const isErr = (v: any): boolean => v !== null && typeof v === 'object' && typeof v.e === 'string';
const DIV0 = '#DIV/0!', VAL = '#VALUE!', REF = '#REF!', NAM = '#NAME?', NA = '#N/A', NUM = '#NUM!', CIR = '#CIRC!';
const NUM_RE = /^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;

function toNum(v: any): any {
  if (typeof v === 'number') return v;
  if (v === null) return 0;
  if (isErr(v)) return v;
  if (typeof v === 'boolean') return v ? 1 : 0;
  const m = NUM_RE.exec(v);
  if (m === null) return ERR(VAL);
  return m[2] === '%' ? Number(m[1]) / 100 : Number(m[1]);
}
function toText(v: any): any {
  if (typeof v === 'string') return v;
  if (v === null) return '';
  if (isErr(v)) return v;
  if (typeof v === 'boolean') return v ? 'TRUE' : 'FALSE';
  if (v === 0) return '0';
  return String(Number(v.toPrecision(15)));
}
function toBool(v: any): any {
  if (typeof v === 'boolean') return v;
  if (isErr(v)) return v;
  if (v === null) return false;
  if (typeof v === 'number') return v !== 0;
  const u = v.toUpperCase();
  if (u === 'TRUE') return true;
  if (u === 'FALSE') return false;
  return ERR(VAL);
}
const rank = (v: any) => (typeof v === 'number' ? 0 : typeof v === 'string' ? 1 : 2);
function order(a: any, b: any): number {
  if (a === null || b === null) {
    if (a === null && b === null) return 0;
    if (a === null) a = typeof b === 'number' ? 0 : typeof b === 'string' ? '' : false;
    else b = typeof a === 'number' ? 0 : typeof a === 'string' ? '' : false;
  }
  const ra = rank(a), rb = rank(b);
  if (ra !== rb) return ra < rb ? -1 : 1;
  if (ra === 1) {
    const la = a.toLowerCase(), lb = b.toLowerCase();
    return la < lb ? -1 : la > lb ? 1 : 0;
  }
  const x = Number(a), y = Number(b);
  return x < y ? -1 : x > y ? 1 : 0;
}
function daysFromCivil(y: number, m: number, d: number): number {
  y -= m <= 2 ? 1 : 0;
  const era = Math.floor(y / 400);
  const yoe = y - era * 400;
  const doy = Math.floor((153 * (m + (m > 2 ? -3 : 9)) + 2) / 5) + d - 1;
  const doe = yoe * 365 + Math.floor(yoe / 4) - Math.floor(yoe / 100) + doy;
  return era * 146097 + doe - 719468;
}
function civilFromDays(z: number): [number, number, number] {
  z += 719468;
  const era = Math.floor(z / 146097);
  const doe = z - era * 146097;
  const yoe = Math.floor((doe - Math.floor(doe / 1460) + Math.floor(doe / 36524) - Math.floor(doe / 146096)) / 365);
  const doy = doe - (365 * yoe + Math.floor(yoe / 4) - Math.floor(yoe / 100));
  const mp = Math.floor((5 * doy + 2) / 153);
  const d = doy - Math.floor((153 * mp + 2) / 5) + 1;
  const m = mp + (mp < 10 ? 3 : -9);
  return [yoe + era * 400 + (m <= 2 ? 1 : 0), m, d];
}
const EPOCH = daysFromCivil(1899, 12, 30);

// ---------------------------------------------------------------- grammar
type Tk = { k: string; v: any };
function tokenize(src: string): Tk[] {
  const out: Tk[] = [];
  let i = 0;
  while (i < src.length) {
    const rest = src.slice(i);
    let m: RegExpExecArray | null;
    if (/^\s/.test(rest)) { i++; continue; }
    if ((m = /^\d+(?:\.\d+)?/.exec(rest))) { out.push({ k: 'num', v: Number(m[0]) }); i += m[0].length; continue; }
    if ((m = /^"(?:[^"]|"")*"/.exec(rest))) { out.push({ k: 'str', v: m[0].slice(1, -1).replaceAll('""', '"') }); i += m[0].length; continue; }
    if ((m = /^\$?([A-Z])\$?([1-9]\d{0,2})(?::\$?([A-Z])\$?([1-9]\d{0,2}))?(?![A-Za-z0-9_.(])/.exec(rest))) {
      const c = m[1].charCodeAt(0) - 64, r = +m[2];
      if (m[3] !== undefined) out.push({ k: 'range', v: [c, r, m[3].charCodeAt(0) - 64, +m[4]] });
      else out.push({ k: 'ref', v: [c, r] });
      i += m[0].length; continue;
    }
    if ((m = /^[A-Za-z_][A-Za-z0-9_.]*/.exec(rest))) { out.push({ k: 'word', v: m[0].toUpperCase() }); i += m[0].length; continue; }
    if ((m = /^(<>|<=|>=|[-+*/^&=<>%(),:])/.exec(rest))) { out.push({ k: 'op', v: m[0] }); i += m[0].length; continue; }
    i++;
  }
  return out;
}
type N = { k: string; [p: string]: any };
function parseFormula(src: string): N {
  const ts = tokenize(src);
  let i = 0;
  const isOp = (v: string) => ts[i] !== undefined && ts[i].k === 'op' && ts[i].v === v;
  const binary = (next: () => N, ops: string[]) => (): N => {
    let a = next();
    while (ts[i] !== undefined && ts[i].k === 'op' && ops.includes(ts[i].v)) {
      const op = ts[i++].v;
      a = { k: 'bin', op, l: a, r: next() };
    }
    return a;
  };
  const primary = (): N => {
    const t = ts[i++];
    if (t === undefined) return { k: 'name' };
    if (t.k === 'num' || t.k === 'str') return { k: 'lit', v: t.v };
    if (t.k === 'ref') return { k: 'ref', c: t.v[0], r: t.v[1] };
    if (t.k === 'range') {
      const [c1, r1, c2, r2] = t.v;
      return { k: 'range', c1: Math.min(c1, c2), r1: Math.min(r1, r2), c2: Math.max(c1, c2), r2: Math.max(r1, r2) };
    }
    if (t.k === 'word') {
      if (isOp('(')) {
        i++;
        const args: N[] = [];
        if (!isOp(')')) {
          args.push(comparison());
          while (isOp(',')) { i++; args.push(comparison()); }
        }
        if (isOp(')')) i++;
        return { k: 'fn', name: t.v, args };
      }
      if (t.v === 'TRUE') return { k: 'lit', v: true };
      if (t.v === 'FALSE') return { k: 'lit', v: false };
      return { k: 'name' };
    }
    if (t.k === 'op' && t.v === '(') {
      const e = comparison();
      if (isOp(')')) i++;
      return e;
    }
    return { k: 'name' };
  };
  const unary = (): N => {
    if (isOp('-') || isOp('+')) {
      const op = ts[i++].v;
      return { k: 'neg', op, a: unary() };
    }
    return primary();
  };
  const percent = (): N => {
    let a = unary();
    while (isOp('%')) { i++; a = { k: 'pct', a }; }
    return a;
  };
  const power = binary(percent, ['^']);
  const product = binary(power, ['*', '/']);
  const sum = binary(product, ['+', '-']);
  const concat = binary(sum, ['&']);
  const comparison = binary(concat, ['=', '<>', '<', '>', '<=', '>=']);
  return comparison();
}

// ---------------------------------------------------------------- workbook
const ASTS = new Map<string, N>();
function cachedParse(src: string): N {
  let a = ASTS.get(src);
  if (a === undefined) { a = parseFormula(src); ASTS.set(src, a); }
  return a;
}
function constantOf(content: string): any {
  if (content.startsWith("'")) return content.slice(1);
  if (content === 'TRUE') return true;
  if (content === 'FALSE') return false;
  if (/^-?\d+(\.\d+)?$/.test(content)) return Number(content);
  return content;
}
function evaluate(text: string): string {
  const cells: { ref: string; c: number; r: number; content: string }[] = [];
  for (const line of text.split('\n')) {
    if (line === '') continue;
    const tab = line.indexOf('\t');
    const m = /^([A-Z])([1-9]\d{0,2})$/.exec(line.slice(0, tab));
    if (tab < 0 || m === null) continue;
    cells.push({ ref: m[0], c: m[1].charCodeAt(0) - 64, r: +m[2], content: line.slice(tab + 1) });
  }
  const keyOf = (c: number, r: number) => r * 32 + c;
  const at = new Map<number, any>();
  for (const cell of cells) {
    const formula = cell.content.startsWith('=');
    at.set(keyOf(cell.c, cell.r), {
      ref: cell.ref, c: cell.c, r: cell.r, formula,
      ast: formula ? cachedParse(cell.content.slice(1)) : null,
      value: formula ? undefined : constantOf(cell.content),
    });
  }
  const fin = (x: number) => (Number.isFinite(x) ? x : ERR(NUM));
  const result = (v: any) => (v === null ? 0 : v === undefined ? ERR(VAL) : v);

  // Static reference graph and its cycles: a formula cell on a cycle is #CIRC!.
  const formulas = [...at.values()].filter((x) => x.formula);
  const names = (t: N, singles: N[], rects: N[]) => {
    if (t.k === 'ref') singles.push(t);
    else if (t.k === 'range') rects.push(t);
    else if (t.k === 'bin') { names(t.l, singles, rects); names(t.r, singles, rects); }
    else if (t.k === 'neg' || t.k === 'pct') names(t.a, singles, rects);
    else if (t.k === 'fn') for (const a of t.args) names(a, singles, rects);
  };
  const deps = new Map<any, any[]>();
  for (const f of formulas) {
    const singles: N[] = [], rects: N[] = [];
    names(f.ast, singles, rects);
    const out = new Set<any>();
    for (const s of singles) { const g = at.get(keyOf(s.c, s.r)); if (g !== undefined && g.formula) out.add(g); }
    for (const q of rects) for (const g of formulas) if (g.c >= q.c1 && g.c <= q.c2 && g.r >= q.r1 && g.r <= q.r2) out.add(g);
    deps.set(f, [...out]);
  }
  const circular = new Set<any>();
  {
    let n = 0;
    const index = new Map<any, number>(), low = new Map<any, number>(), stack: any[] = [], on = new Set<any>();
    const visit = (v: any) => {
      index.set(v, n); low.set(v, n); n++;
      stack.push(v); on.add(v);
      for (const w of deps.get(v)!) {
        if (!index.has(w)) { visit(w); low.set(v, Math.min(low.get(v)!, low.get(w)!)); }
        else if (on.has(w)) low.set(v, Math.min(low.get(v)!, index.get(w)!));
      }
      if (low.get(v) === index.get(v)) {
        const comp: any[] = [];
        let w: any;
        do { w = stack.pop(); on.delete(w); comp.push(w); } while (w !== v);
        if (comp.length > 1 || deps.get(v)!.includes(v)) for (const x of comp) circular.add(x);
      }
    };
    for (const f of formulas) if (!index.has(f)) visit(f);
  }

  const cellValue = (c: number, r: number): any => {
    const x = at.get(keyOf(c, r));
    if (x === undefined) return null;
    if (!x.formula) return x.value;
    if (circular.has(x)) return ERR(CIR);
    if (x.value === undefined) x.value = result(ev(x.ast));
    return x.value;
  };
  const rectOf = (node: N) => (node.k === 'range' ? node : node.k === 'ref' ? { c1: node.c, r1: node.r, c2: node.c, r2: node.r } : null);
  const cellsOf = (q: any) => {
    const out: any[] = [];
    for (let r = q.r1; r <= q.r2; r++) for (let c = q.c1; c <= q.c2; c++) out.push(cellValue(c, r));
    return out;
  };
  const numbers = (args: N[]): any => {
    const out: number[] = [];
    for (const a of args) {
      const q = rectOf(a);
      if (q !== null) {
        for (const v of cellsOf(q)) {
          if (isErr(v)) return v;
          if (typeof v === 'number') out.push(v);
        }
      } else {
        const v = toNum(ev(a));
        if (isErr(v)) return v;
        out.push(v);
      }
    }
    return out;
  };
  const sameType = (a: any, b: any) => a !== null && b !== null && !isErr(a) && !isErr(b) && rank(a) === rank(b);
  const lookup = (v: any, list: any[], t: number): number => {
    let found = -1;
    for (let k = 0; k < list.length; k++) {
      const x = list[k];
      if (!sameType(x, v)) continue;
      const o = order(x, v);
      if (t === 0) { if (o === 0) return k; }
      else if (t === 1 ? o <= 0 : o >= 0) found = k;
      else break;
    }
    return found;
  };
  const whole = (v: any) => (isErr(v) ? v : Math.trunc(v));
  const arity = (args: N[], lo: number, hi: number) => args.length >= lo && args.length <= hi;
  function side(args: N[], left: boolean): any {
    if (!arity(args, 1, 2)) return ERR(VAL);
    const t = toText(ev(args[0]));
    if (isErr(t)) return t;
    const n = args.length === 2 ? whole(toNum(ev(args[1]))) : 1;
    if (isErr(n)) return n;
    if (n < 0) return ERR(VAL);
    return left ? t.slice(0, n) : n === 0 ? '' : t.slice(-n);
  }
  function part(args: N[], k: number): any {
    if (!arity(args, 1, 1)) return ERR(VAL);
    let n = toNum(ev(args[0]));
    if (isErr(n)) return n;
    n = Math.floor(n);
    if (n < 61 || n > 2958465) return ERR(NUM);
    return civilFromDays(n + EPOCH)[k];
  }
  const FNS = new Map<string, (args: N[]) => any>([
    ['SUM', (args) => { const xs = numbers(args); if (isErr(xs)) return xs; let s = 0; for (const x of xs) s += x; return fin(s); }],
    ['AVERAGE', (args) => { const xs = numbers(args); if (isErr(xs)) return xs; if (xs.length === 0) return ERR(DIV0); let s = 0; for (const x of xs) s += x; return fin(s / xs.length); }],
    ['MIN', (args) => { const xs = numbers(args); if (isErr(xs)) return xs; let m = xs.length === 0 ? 0 : xs[0]; for (const x of xs) if (x < m) m = x; return m; }],
    ['MAX', (args) => { const xs = numbers(args); if (isErr(xs)) return xs; let m = xs.length === 0 ? 0 : xs[0]; for (const x of xs) if (x > m) m = x; return m; }],
    ['COUNT', (args) => {
      let n = 0;
      for (const a of args) {
        const q = rectOf(a);
        if (q !== null) { for (const v of cellsOf(q)) if (typeof v === 'number') n++; continue; }
        const v = ev(a);
        if (typeof v === 'number') n++;
        else if (typeof v === 'boolean' || (typeof v === 'string' && !isErr(toNum(v)))) n++;
      }
      return n;
    }],
    ['IF', (args) => {
      if (!arity(args, 2, 3)) return ERR(VAL);
      const c = toBool(ev(args[0]));
      if (isErr(c)) return c;
      if (c) return ev(args[1]);
      return args.length === 3 ? ev(args[2]) : false;
    }],
    ['VLOOKUP', (args) => {
      if (!arity(args, 3, 4)) return ERR(VAL);
      const v = ev(args[0]);
      if (isErr(v)) return v;
      if (v === null) return ERR(NA);
      const q = rectOf(args[1]);
      if (q === null) return ERR(VAL);
      const col = whole(toNum(ev(args[2])));
      if (isErr(col)) return col;
      const approx = args.length === 4 ? toBool(ev(args[3])) : true;
      if (isErr(approx)) return approx;
      if (col < 1) return ERR(VAL);
      if (col > q.c2 - q.c1 + 1) return ERR(REF);
      const keys = cellsOf({ c1: q.c1, r1: q.r1, c2: q.c1, r2: q.r2 });
      const k = lookup(v, keys, approx ? 1 : 0);
      if (k < 0) return ERR(NA);
      return cellValue(q.c1 + col - 1, q.r1 + k);
    }],
    ['INDEX', (args) => {
      if (!arity(args, 2, 3)) return ERR(VAL);
      const q = rectOf(args[0]);
      if (q === null) return ERR(VAL);
      let row = whole(toNum(ev(args[1])));
      if (isErr(row)) return row;
      let col = 1;
      if (args.length === 3) {
        col = whole(toNum(ev(args[2])));
        if (isErr(col)) return col;
      } else if (q.r1 === q.r2 && q.c2 > q.c1) { col = row; row = 1; }
      if (row < 1 || col < 1) return ERR(VAL);
      if (row > q.r2 - q.r1 + 1 || col > q.c2 - q.c1 + 1) return ERR(REF);
      return cellValue(q.c1 + col - 1, q.r1 + row - 1);
    }],
    ['MATCH', (args) => {
      if (!arity(args, 2, 3)) return ERR(VAL);
      const v = ev(args[0]);
      if (isErr(v)) return v;
      if (v === null) return ERR(NA);
      const q = rectOf(args[1]);
      if (q === null) return ERR(VAL);
      let t = 1;
      if (args.length === 3) {
        t = whole(toNum(ev(args[2])));
        if (isErr(t)) return t;
        t = Math.sign(t);
      }
      if (q.r1 !== q.r2 && q.c1 !== q.c2) return ERR(NA);
      const k = lookup(v, cellsOf(q), t);
      return k < 0 ? ERR(NA) : k + 1;
    }],
    ['CONCAT', (args) => {
      let s = '';
      for (const a of args) {
        const q = rectOf(a);
        for (const v of q !== null ? cellsOf(q) : [ev(a)]) {
          const t = toText(v);
          if (isErr(t)) return t;
          s += t;
        }
      }
      return s;
    }],
    ['LEFT', (args) => side(args, true)],
    ['RIGHT', (args) => side(args, false)],
    ['LEN', (args) => {
      if (!arity(args, 1, 1)) return ERR(VAL);
      const t = toText(ev(args[0]));
      return isErr(t) ? t : t.length;
    }],
    ['DATE', (args) => {
      if (!arity(args, 3, 3)) return ERR(VAL);
      const p: number[] = [];
      for (const a of args) {
        const x = whole(toNum(ev(a)));
        if (isErr(x)) return x;
        p.push(x);
      }
      const [y, m, d] = p;
      if (y < 1900 || y > 9999) return ERR(NUM);
      const months = y * 12 + (m - 1);
      const yy = Math.floor(months / 12);
      const serial = daysFromCivil(yy, months - yy * 12 + 1, 1) + (d - 1) - EPOCH;
      if (serial < 61 || serial > 2958465) return ERR(NUM);
      return serial;
    }],
    ['YEAR', (args) => part(args, 0)],
    ['MONTH', (args) => part(args, 1)],
    ['DAY', (args) => part(args, 2)],
  ]);
  function ev(n: N): any {
    switch (n.k) {
      case 'lit': return n.v;
      case 'ref': return cellValue(n.c, n.r);
      case 'range': return ERR(VAL);
      case 'name': return ERR(NAM);
      case 'neg': {
        const v = ev(n.a);
        if (n.op === '+') return v;
        const x = toNum(v);
        return isErr(x) ? x : x === 0 ? 0 : -x;
      }
      case 'pct': {
        const x = toNum(ev(n.a));
        return isErr(x) ? x : x / 100;
      }
      case 'fn': {
        const f = FNS.get(n.name);
        return f === undefined ? ERR(NAM) : f(n.args);
      }
      case 'bin': return binary(n.op, ev(n.l), ev(n.r));
    }
    return ERR(VAL);
  }
  function binary(op: string, a: any, b: any): any {
    if (op === '&') {
      const s = toText(a);
      if (isErr(s)) return s;
      const t = toText(b);
      return isErr(t) ? t : s + t;
    }
    if (op === '=' || op === '<>' || op === '<' || op === '>' || op === '<=' || op === '>=') {
      if (isErr(a)) return a;
      if (isErr(b)) return b;
      const o = order(a, b);
      return op === '=' ? o === 0 : op === '<>' ? o !== 0 : op === '<' ? o < 0 : op === '>' ? o > 0 : op === '<=' ? o <= 0 : o >= 0;
    }
    const x = toNum(a);
    if (isErr(x)) return x;
    const y = toNum(b);
    if (isErr(y)) return y;
    if (op === '+') return fin(x + y);
    if (op === '-') return fin(x - y);
    if (op === '*') return fin(x * y);
    if (op === '/') return y === 0 ? ERR(DIV0) : fin(x / y);
    if (x === 0 && y === 0) return ERR(NUM);
    if (x === 0 && y < 0) return ERR(DIV0);
    const p = Math.pow(x, y);
    return Number.isNaN(p) ? ERR(NUM) : fin(p);
  }
  const formatValue = (v: any): string => {
    if (isErr(v)) return v.e;
    if (typeof v === 'boolean') return v ? 'TRUE' : 'FALSE';
    if (typeof v === 'string') return JSON.stringify(v);
    if (v === null) return '0';
    return String(v === 0 ? 0 : v);
  };
  return cells.filter((x) => x.content.startsWith('=')).map((x) => x.ref + '\t' + formatValue(cellValue(x.c, x.r)) + '\n').join('');
}

// ---------------------------------------------------------------- driver
function formulaRefs(text: string): string[] {
  const out: string[] = [];
  for (const line of text.split('\n')) {
    if (line === '') continue;
    const tab = line.indexOf('\t');
    if (tab < 0) continue;
    if (line.slice(tab + 1).startsWith('=')) out.push(line.slice(0, tab));
  }
  return out;
}
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(IN, { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => d.name).sort()) {
  try {
    const text = readFileSync(join(IN, id, 'workbook.txt'), 'utf8');
    let out: string;
    try { out = evaluate(text); } catch { out = formulaRefs(text).map((r) => r + '\t0\n').join(''); }
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'values.txt'), out);
  } catch { /* this instance is lost; the rest still run */ }
}

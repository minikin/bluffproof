import fc from "fast-check";
import { SPEC_SLUG, evaluateWire, isValidAddr, toU32Big, fromU32Big, blockSizeBig, type Ipv4Addr, type CidrBlock } from "../../ts/specs/ipv4Cidr.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":42}}',
  '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":20,"c":30,"d":40},"prefix":32},"probeIp":{"a":255,"b":255,"c":255,"d":255}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":5},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":33},"probeIp":{"a":192,"b":168,"c":1,"d":5}}',
  '{"primary":{"addr":{"a":172,"b":16,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":172,"b":17,"c":0,"d":0},"prefix":16},"probeIp":{"a":172,"b":16,"c":255,"d":255}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":1,"d":0}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":1,"d":255}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":2,"d":0}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":0,"d":255}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":127},"prefix":32},"other":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":127}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":127},"prefix":32},"probeIp":{"a":192,"b":168,"c":1,"d":128}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":127}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":128}}',
  '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":256,"b":0,"c":0,"d":0}}',
  '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":256,"c":0,"d":0}}',
  '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":256,"d":0}}',
  '{"primary":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":256}}',
  '{"primary":{"addr":{"a":257,"b":0,"c":0,"d":0},"prefix":8},"other":{"addr":{"a":10,"b":257,"c":0,"d":0},"prefix":16},"probeIp":{"a":10,"b":0,"c":257,"d":0}}',
  '{"primary":{"addr":{"a":10,"b":256,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":10,"b":0,"c":256,"d":0},"prefix":24},"probeIp":{"a":10,"b":0,"c":0,"d":260}}',
  '{"primary":{"addr":{"a":10,"b":0,"c":0,"d":257},"prefix":24},"other":{"addr":{"a":256,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
];

export const invalidInputs: string[] = [
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24,"extra":1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":9007199254740992},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
  '{"primary":{"addr":{"a":-1,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24.5},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":1e1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
  '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":-0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
];

const octetArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 18, arbitrary: fc.integer({ min: 0, max: 255 }) },
  { weight: 1, arbitrary: fc.constant(256) },
  { weight: 1, arbitrary: fc.integer({ min: 257, max: 300 }) },
);

const addrArb: fc.Arbitrary<Ipv4Addr> = fc.record({
  a: octetArb,
  b: octetArb,
  c: octetArb,
  d: octetArb,
});

const prefixArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 8, 16, 24, 31, 32) },
  { weight: 7, arbitrary: fc.integer({ min: 0, max: 32 }) },
  { weight: 1, arbitrary: fc.integer({ min: 33, max: 40 }) },
);

const cidrArb: fc.Arbitrary<CidrBlock> = fc
  .record({
    addr: addrArb,
    prefix: prefixArb,
    align: fc.integer({ min: 0, max: 5 }),
  })
  .map(({ addr, prefix, align }) => {
    if (align !== 0 && prefix <= 32 && isValidAddr(addr)) {
      const sz = blockSizeBig(prefix);
      const masked = (toU32Big(addr) / sz) * sz;
      return { addr: fromU32Big(masked), prefix };
    }
    return { addr, prefix };
  });

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    primary: cidrArb,
    other: cidrArb,
    probeIp: addrArb,
    otherMode: fc.integer({ min: 0, max: 9 }),
    probeMode: fc.integer({ min: 0, max: 7 }),
  })
  .map(({ primary, other, probeIp, otherMode, probeMode }) => {
    let chosenOther = other;
    let chosenProbe = probeIp;

    if (
      isValidAddr(primary.addr) &&
      primary.prefix <= 32 &&
      toU32Big(primary.addr) % blockSizeBig(primary.prefix) === 0n
    ) {
      const net = toU32Big(primary.addr);
      const sz = blockSizeBig(primary.prefix);
      const bcast = net + sz - 1n;

      if (otherMode === 0) {
        chosenOther = { addr: fromU32Big(net), prefix: 32 };
      } else if (otherMode === 1) {
        chosenOther = { addr: fromU32Big(bcast), prefix: 32 };
      } else if (otherMode === 2 && bcast < 4_294_967_295n) {
        chosenOther = { addr: fromU32Big(bcast + 1n), prefix: 32 };
      } else if (otherMode === 3 && net > 0n) {
        chosenOther = { addr: fromU32Big(net - 1n), prefix: 32 };
      }

      if (probeMode === 0) {
        chosenProbe = { ...primary.addr };
      } else if (probeMode === 1) {
        chosenProbe = fromU32Big(bcast);
      } else if (probeMode === 2 && bcast < 4_294_967_295n) {
        chosenProbe = fromU32Big(bcast + 1n);
      } else if (probeMode === 3 && net > 0n) {
        chosenProbe = fromU32Big(net - 1n);
      } else if (probeMode === 4 && sz >= 257n) {
        chosenProbe = { ...primary.addr, d: 256 };
      }
    }

    return JSON.stringify({
      primary,
      other: chosenOther,
      probeIp: chosenProbe,
    });
  });

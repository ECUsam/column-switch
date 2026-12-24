# Rational Switch

[Paper · Rev. 8](paper/Rational_Switch.pdf) · [Theorem 5.1 in Lean](formal/rational/Realized.lean) · [Rust](benchmarks/cst2-linux/base/src/protocol/rational.rs) · [Measurements](benchmarks/tokyo/) · [Reproduce](#reproduce)

**Which message does a column sample test?** In a list-decoding regime, several messages can explain a table. Choosing one after seeing the sample lets a prover choose a different explanation for each column.

Rational Switch changes codes once. The first polynomial reply fixes a message by polynomial division **before** the head queries. The second certifies the part of that message left after nine folds. Both checks reuse the same authenticated tail columns. Exact agreement supports and two anchors recover one matrix across accepted openings.

The public edition includes the main text and references. Start with the notation on p. 7, the eight online steps on p. 13 and the offline extractor on p. 14. Appendix numbers refer to the full manuscript.

## From the protocol to the proof

| Question | Paper | Checked construction |
| --- | --- | --- |
| When does a projection come from one matrix? | §4 | [Exact supports](formal/rational/Projection.lean) · [Two anchors](formal/rational/Corollary43.lean) |
| What fixes the message at a pole? | §5 | [Multiplier event](formal/rational/GoodRS.lean) · [Unique quotient](formal/rational/GoodUnique.lean) · [Second reply](formal/rational/TailDirect.lean) |
| Where do query order and opening evidence come from? | §5.3, p. 16 | [One adaptive program](formal/rational/ClockPlan.lean) · [Correspondence](formal/rational/ClockCorresponds.lean) · [Acceptance](formal/rational/RequestOpen.lean) |

For a fixed field and profile and $1\le t\le 2^{128}$, the finite ideal experiment gives $\Pr[\mathsf{Bad}_2]<0.522\,t/2^{128}$. The verifier checks each opening against visible requests, replies and work receipts. The Lean theorem takes the scalar list bound, code and layout data, and a typed request decoder with the prescribed draw bijections. Byte framing, the Rust implementation, concrete hashes and the P1 comparison are outside its scope.

## Standard v4

The [prover and verifier](benchmarks/cst2-linux/base/src/protocol/rational.rs) use a [shared multiproof](benchmarks/cst2-linux/base/src/merkle.rs) and [31-bit packing](benchmarks/cst2-linux/base/src/wire31.rs). Standard has a worst-case cap of **80,901 bytes** including the commitment. [Compact](benchmarks/certificates/) doubles the tail length and lowers the cap to **77,966 bytes**. The measurements below use Standard.

| Field | Method | Prove (ms) | Verify (ms) | Total (ms) | KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| BabyBear | **Rational v4** | 18.52 | 0.294 | 18.81 | 76.25 |
| | WHIR-J8 | 120.61 | 0.468 | 121.08 | 95.97 |
| | WHIR-C2 | 36.89 | 0.485 | 37.37 | 86.54 |
| KoalaBear | **Rational v4** | 18.54 | 0.293 | 18.84 | 76.11 |
| | WHIR-J8 | 120.68 | 0.457 | 121.14 | 96.13 |
| | WHIR-C2 | 36.75 | 0.471 | 37.22 | 86.50 |

Medians over 48 matched inputs of $2^{20}$ elements per field on one Tokyo Xeon 6982P-C VM, four physical cores and eight threads. Total is the median of commit, open and one verification summed per process. WHIR verifies in memory. Rational Switch verifies from bytes. WHIR-C2 assumes a capacity conjecture. The implementations use different security assumptions.

[Table 2](paper/Rational_Switch.pdf#page=17) separates commit and open for all six methods. On BabyBear, v4 reduces the median opening time from Hybrid’s 12.02 ms to 5.49 ms while increasing the commitment time from 7.66 ms to 13.01 ms. Taylor–RAA minimizes proving time. Including one verification favors v4 over Taylor–RAA on 90 of the 96 paired inputs.

## Reproduce

Run from the repository root. Python 3.12 uses only the standard library.

```sh
python3 -B reproduce.py
```

To regenerate the full Table 2 body, run `python3 -B benchmarks/tokyo/audit.py --tex`.

The replay checks the frozen inputs, [parameter certificates](benchmarks/certificates/), all [576 observations](benchmarks/tokyo/raw.csv) and the paired summaries. To rebuild the [Lean 4.36.0 audit](https://github.com/ECUsam/column-switch/actions/runs/51511005255) with elan and Git installed, run

```sh
(cd formal/rational && lake exe cache get)
python3 -B reproduce.py --lean
```

For new timings, use a clean checkout on [x86-64 Linux](benchmarks/cst2-linux/) with at least eight logical CPUs.

```sh
(cd benchmarks/cst2-linux && bash run.sh)
```

**AI disclosure.** AI generated all original content, including the mathematics, proofs, code, figures, analysis and text. Humans set the research direction.

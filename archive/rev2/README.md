# Hybrid Rev2

[Current revision](../../paper/) · [Rev2 main text](Column_Switch_Hybrid_Rev2_Main.pdf) · [Full Rev2 manuscript](Column_Switch_Hybrid_Rev2.pdf) · [Appendices](Column_Switch_Appendices.pdf) · [D.3](Column_Switch_Appendix_D3.pdf)

## Reproduce an earlier result

The [v8 package](Column_Switch_Hybrid_Rev2.zip) accompanies the 95-page manuscript. The [v6 package](Column_Switch_Hybrid_Rev2_v6.zip) is the exact input for both earlier reviews. For the review scripts, use a separate directory with the v6 file named `Column_Switch_Hybrid_Rev2.zip`.

| Review of v6 | Report | Reproduction |
|---|---|---|
| Security review | [PDF](Column_Switch_Security_Review.pdf) | [Checks](Column_Switch_Security_Review.zip) |
| Second proof review | [PDF](Column_Switch_Proof_Review_II.pdf) | [Checks](Column_Switch_Proof_Review_II.zip) |

The [development checkout](Column_Switch_Rust_Worktree.zip) preserves earlier Rust experiments. The [original 42-file manifest](SHA256SUMS) uses paths from the [previous directory](https://github.com/ECUsam/column-switch/tree/74dcc34ae5f76d3ad3837e3e865e05a936b47156/hybrid). Run `python -B reproduce.py --check` from the current repository root to verify the same bytes after relocation. The unchanged [Rust crate](../../hybrid/wide/), [Linux records](../../benchmarks/) and [Lean archive](../../formal/evidence/) are shared with Rev3.

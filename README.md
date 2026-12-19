# BLINCS

*Zooko Wilcox (Shielded Labs) with extensive use of AI*

**SLINCS** is a framework for stateless post-quantum signatures; **BLINCS** instantiates it with keyed BLAKE3 (48-byte verifying keys, 6,656-byte signatures, 560 compressions to verify a 0–64 B message, and 10^9 signatures per key). The security target is MU-EUF-CMA across 10^15 keys, checked in Lean 4 and HOL Light. See the [BLINCS web portal](https://servil-software-factory.github.io/blincs-paper/) and [the Rust implementation](https://github.com/servil-software-factory/blincs).

## Documents

- [Design Rationale and Scope](SLINCS_DESIGN_AND_MOTIVATION.pdf) · [LaTeX](SLINCS_DESIGN_AND_MOTIVATION.tex)
- [BLINCS Specification](BLINCS_SPEC.pdf) · [LaTeX](BLINCS_SPEC.tex) · [KATs](blincs_v2_kat.json)
- [SLINCS: Stateless Digital Signatures from Symmetric Primitives](BLINCS_SECURITY_REDUCTION.pdf) · [LaTeX](BLINCS_SECURITY_REDUCTION.tex) · [Lean 4 & HOL Light proofs](lean/README.md)
- [BLINCS in Context: Post-Quantum Signature Trade-Offs](BLINCS_COMPARISON.pdf) · [LaTeX](BLINCS_COMPARISON.tex)
- [BLINCS White-Box Cryptanalysis](https://devonjonte.github.io/blincs-paper/BLINCS_WHITEBOX.pdf) ([PR #119](https://github.com/servil-software-factory/blincs-paper/pull/119)) · [Primitive Headroom Chart](https://servil-software-factory.github.io/blincs-paper/margins.html)
- [Thirteen-Family SLINCS-Sufficiency Frontier (`W1`–`W3`)](https://devonjonte.github.io/blincs-paper/slincs-sufficiency.html) · [Exact Algebraic Structure at the Symmetric Frontier (PDF)](https://devonjonte.github.io/blincs-paper/SYMMETRIC_FRONTIER_CRYPTO.pdf) · [`hash-collision-frontier` Toolkit](https://github.com/devonjonte/hash-collision-frontier)

## Reproduce the checks

From this directory, with Python 3, a C11 compiler, Lean 4.36.0, and HOL Light 3.2.0 (`lean` and `hol.sh` on `PATH`):

```sh
(
  set -eu
  python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json
  python3 -B check_fors_bounds.py
  python3 -B check_comparison_counts.py

  mkdir -p "$HOME/tmp"
  work=$(mktemp -d "$HOME/tmp/blincs-kat.XXXXXXXX")
  trap 'rm -rf "$work"' EXIT
  cc -O3 -std=c11 -Wall -Wextra -Werror gen_kat_v2.c -o "$work/gen_kat_v2"
  "$work/gen_kat_v2" "$work/check.json"
  cmp blincs_v2_kat.json "$work/check.json"
  sh lean/check_suite.sh all
)
```

[RECEIPTS.tsv](RECEIPTS.tsv) records byte lengths, SHA-256, and BLAKE3 digests for all other tracked files.

## License

Multi-licensed under your choice of [MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE), [TGPPL-1.0](LICENSE-TGPPL), or [BOSL-1.0](LICENSE-BOSL.txt).

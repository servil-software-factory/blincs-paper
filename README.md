> **WARNING — DEPRECATED: stand by for new revision.**
> [`BLINCS_SPEC.pdf`](https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_SPEC.pdf) and the other documents, specification, and test vectors currently published on `blincs-paper` `main` describe a **superseded** revision of BLINCS (`48 B` verifying keys / `6,656 B` signatures). Do not deploy or build against this revision. The **current definition** of BLINCS (**Option 3 + Design X**) is in [**`servil-software-factory/blincs-paper#162`**](https://github.com/servil-software-factory/blincs-paper/issues/162) (starting at the [Option 3 decision update](https://github.com/servil-software-factory/blincs-paper/issues/162#issuecomment-8016152182) and [Design X lock](https://github.com/servil-software-factory/blincs-paper/issues/162#issuecomment-8018365011)), and is implemented in [`servil-software-factory/blincs`](https://github.com/servil-software-factory/blincs).

# BLINCS

*Zooko Wilcox (Shielded Labs) with extensive use of AI*

**SLINCS** is a framework for stateless post-quantum signatures; **BLINCS** instantiates it with keyed BLAKE3 (48-byte verifying keys, 6,656-byte signatures, 560 compressions to verify a 0–64 B message, and 10^9 signatures per key). The security target is MU-EUF-CMA across 10^15 keys, checked in Lean 4 and HOL Light. See the [BLINCS web portal](https://servil-software-factory.github.io/blincs-paper/) and [the Rust implementation](https://github.com/servil-software-factory/blincs).

## Documents

- [Design Rationale and Scope](SLINCS_DESIGN_AND_MOTIVATION.pdf) · [LaTeX](SLINCS_DESIGN_AND_MOTIVATION.tex)
- [BLINCS Specification](BLINCS_SPEC.pdf) · [LaTeX](BLINCS_SPEC.tex) · [KATs](blincs_v2_kat.json)
- [SLINCS: Stateless Digital Signatures from Symmetric Primitives](BLINCS_SECURITY_REDUCTION.pdf) · [LaTeX](BLINCS_SECURITY_REDUCTION.tex) · [Lean 4 & HOL Light proofs](lean/README.md)
- [BLINCS in Context: Post-Quantum Signature Trade-Offs](BLINCS_COMPARISON.pdf) · [LaTeX](BLINCS_COMPARISON.tex)
- [BLINCS White-Box Cryptanalysis](https://github.com/devonjonte/blincs-paper/blob/e51e378/BLINCS_WHITEBOX.pdf) · [Primitive Headroom Chart](https://servil-software-factory.github.io/blincs-paper/margins.html)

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

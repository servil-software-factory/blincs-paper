# Lean 4 and HOL Light Proofs

Machine-checked formalizations for results **M1–M32** of [`BLINCS_SECURITY_REDUCTION.pdf`](../BLINCS_SECURITY_REDUCTION.pdf) (see *Dual Formal Verification* and *Verification Scope and Trust Boundary* there for theorem statements, audit counts, and verification scope).

## Entry theorems

- **Lean 4:** [`SlincsV2Capped.lean`](SlincsV2Capped.lean) — `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`
- **HOL Light:** [`slincs_v2_packed.ml`](slincs_v2_packed.ml) — `SLINCS128_PACKED_CAPPED_MU_SUF_CMA`, and [`slincs_v2_early.ml`](slincs_v2_early.ml) — `SLINCS128_EARLY_CAPPED_MU_SUF_CMA`

Each entry theorem bounds the probability of a fresh (message, signature) pair. Every MU-EUF-CMA forgery is such a pair, so the bound applies to MU-EUF-CMA (Remark 2 of the reduction paper).

## Reproduce

Requires **Lean 4.36.0** on `PATH` and **HOL Light 3.2.0** (OCaml 5.2.1) with `hol.sh` on `PATH`. Run from the repository root:

```sh
sh lean/check_suite.sh lean      # Lean 4 proof modules
sh lean/check_suite.sh hol       # HOL Light proof modules
sh lean/check_suite.sh appendix  # Appendix A helper scripts
sh lean/check_suite.sh binomial  # FORS binomial certificates
sh lean/check_suite.sh all       # Full dual-kernel suite
```

`lean/check_suite.sh` defines the build order and checks exit codes, zero warnings, and allowed axioms on every file. The suite uses only Lean's `propext`, `Classical.choice`, `Quot.sound` and HOL Light's `ETA_AX`, `SELECT_AX`, `INFINITY_AX`.

## Related directories

- `Blincs128/`, the Lake project files, and `VerifyKat.lean` are archival; `check_suite.sh` runs the active suite above.
- Companion white-box ARX and verifier-model Lean theorems are linked from [`BLINCS_WHITEBOX.pdf`](https://github.com/devonjonte/blincs-paper/blob/e51e378/BLINCS_WHITEBOX.pdf).

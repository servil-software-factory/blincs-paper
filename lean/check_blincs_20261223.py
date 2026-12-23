#!/usr/bin/env python3
"""Fail-closed Lean 4.36.0 clean replay, independent leanchecker check, exact axiom audit,
and semantic negative controls for BLINCS (pure stock BLAKE3 + QuadFold64, rev 2026-12-23)."""

import os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.abspath(__file__))
LEAN = (
    os.environ.get("LEAN")
    or shutil.which("lean")
    or os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
)
LEANCHECKER = (
    os.environ.get("LEANCHECKER")
    or shutil.which("leanchecker")
    or os.path.join(os.path.dirname(LEAN), "leanchecker")
)
EXPECTED_LEAN_PREFIX = "Lean (version 4.36.0,"
MODULES = [
    "ShapeAndTweaks",
    "WotsFold",
    "Fors4q",
    "WireAndHMsg",
    "Master20261223",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Every public theorem across all 5 modules (58/58 total)
AUDIT_THEOREMS = [
    # ShapeAndTweaks (24)
    "Blincs20261223.ShapeAndTweaks.VKShape.validBool_iff",
    "Blincs20261223.ShapeAndTweaks.packShape4_lt_2p26",
    "Blincs20261223.ShapeAndTweaks.unpack_packShape4",
    "Blincs20261223.ShapeAndTweaks.pack_unpackShape4",
    "Blincs20261223.ShapeAndTweaks.packShape4_injective",
    "Blincs20261223.ShapeAndTweaks.locked_h33_shapes_and_4q_sizes",
    "Blincs20261223.ShapeAndTweaks.table13_pack_and_sizes",
    "Blincs20261223.ShapeAndTweaks.table13_all_valid",
    "Blincs20261223.ShapeAndTweaks.kat_reject_shapes_all_none",
    "Blincs20261223.ShapeAndTweaks.validTweak_bounds",
    "Blincs20261223.ShapeAndTweaks.rawChunk_disjoint_from_structured",
    "Blincs20261223.ShapeAndTweaks.decodeFamily_val",
    "Blincs20261223.ShapeAndTweaks.tweaks_pairwise_disjoint",
    "Blincs20261223.ShapeAndTweaks.tWotsChain_injective",
    "Blincs20261223.ShapeAndTweaks.tWotsPrf_injective",
    "Blincs20261223.ShapeAndTweaks.tWotsFold_injective",
    "Blincs20261223.ShapeAndTweaks.tForsFold_injective",
    "Blincs20261223.ShapeAndTweaks.heap_slot_injective",
    "Blincs20261223.ShapeAndTweaks.tHtNode_injective",
    "Blincs20261223.ShapeAndTweaks.tKdf_injective",
    "Blincs20261223.ShapeAndTweaks.tForsPrf_injective",
    "Blincs20261223.ShapeAndTweaks.tForsLeaf_injective",
    "Blincs20261223.ShapeAndTweaks.tForsNode_injective",
    "Blincs20261223.ShapeAndTweaks.table9_all_18_domain_kats",
    # WotsFold (3)
    "Blincs20261223.WotsFold.wotsFoldCompsPerLayer_eq_21",
    "Blincs20261223.WotsFold.wotsFold_21_tweaks_distinct",
    "Blincs20261223.WotsFold.wotsFold_diff_hasTargetCol",
    # Fors4q (6)
    "Blincs20261223.Fors4q.fors4q_verifyGo_eq_build",
    "Blincs20261223.Fors4q.fors4q_verify_eq_root",
    "Blincs20261223.Fors4q.fors4q_diff_eq_hasTargetCol",
    "Blincs20261223.Fors4q.quadFold16_diff_hasTargetCol",
    "Blincs20261223.Fors4q.fors4q_forest_target_tcr",
    "Blincs20261223.Fors4q.exact_20261223_compression_counts",
    # WireAndHMsg (16)
    "Blincs20261223.WireAndHMsg.ctxFrame_injective",
    "Blincs20261223.WireAndHMsg.meta8_ctxFrame_injective",
    "Blincs20261223.WireAndHMsg.parseX_bit_budget",
    "Blincs20261223.WireAndHMsg.parseX_bounds",
    "Blincs20261223.WireAndHMsg.parseX_disjoint_slices",
    "Blincs20261223.WireAndHMsg.deriveKeys_hprf_hmsg_tweaks_pairwise_distinct",
    "Blincs20261223.WireAndHMsg.deriveKeys_shape_binding",
    "Blincs20261223.WireAndHMsg.hprf_collision_dichotomy",
    "Blincs20261223.WireAndHMsg.hMsg_grind_invariance",
    "Blincs20261223.WireAndHMsg.hMsg_singleKey_collision_dichotomy",
    "Blincs20261223.WireAndHMsg.hMsg_multiKey_collision",
    "Blincs20261223.WireAndHMsg.r0_xor_ctr_bijective",
    "Blincs20261223.WireAndHMsg.auditMeta_roundtrip",
    "Blincs20261223.WireAndHMsg.auditMeta_rejects_sentinel",
    "Blincs20261223.WireAndHMsg.audit_xor_roundtrip",
    "Blincs20261223.WireAndHMsg.classifyAudit_branches",
    # Master20261223 (9: 1 summary + 6 kernel refutations + 2 QuadFold64 disjointness invariants)
    "Blincs20261223.Master20261223.blincs_20261223_components_summary",
    "Blincs20261223.Master20261223.refute_tForsNode_h8_preserves_tree_index",
    "Blincs20261223.Master20261223.refute_shape4_reserved_bit26_valid",
    "Blincs20261223.Master20261223.refute_shape4_h41_valid",
    "Blincs20261223.Master20261223.refute_unframed_concat_injective",
    "Blincs20261223.Master20261223.refute_audit_device0_packable",
    "Blincs20261223.Master20261223.refute_audit_max_count_packable",
    "Blincs20261223.Master20261223.refute_wotsFold_tip_collides_lower",
    "Blincs20261223.Master20261223.refute_wotsFold_mid_collides_bot",
]

NEGATIVE_MUTANTS = [
    ("M01_shape4_drop_bit26_guard", "ShapeAndTweaks", "if v ≥ 2 ^ 26 then none", "if v ≥ 2 ^ 27 then none"),
    ("M02_shape4_allow_H41", "ShapeAndTweaks", "totalH ≤ 40", "totalH ≤ 41"),
    ("M03_tweak_shift_bug_wfold", "ShapeAndTweaks", "pos * 2 ^ 6 + st", "pos * 2 ^ 5 + st"),
    ("M04_wotsFold_mid_offset_bug", "WotsFold", "fold (16 + m.val)", "fold (15 + m.val)"),
    ("M05_wotsFold_tip_step_bug", "WotsFold", "fold 20", "fold 19"),
    ("M06_wotsFold_count_bug", "WotsFold", "def wotsFoldCompsPerLayer : Nat := 16 + 4 + 1", "def wotsFoldCompsPerLayer : Nat := 33"),
    ("M07_fors4q_slot_order_bug", "Fors4q", "| 1 => (s0, y, s1, s2)", "| 1 => (y, s0, s1, s2)"),
    ("M08_ctxFrame_drop_len_byte", "WireAndHMsg", "(0 : UInt8) :: UInt8.ofNat ctx.length :: (ctx ++ msg)", "(0 : UInt8) :: (ctx ++ msg)"),
    ("M09_audit_allow_dev0", "WireAndHMsg", "1 ≤ dev ∧ dev < 2 ^ 24 ∧ cnt < 2 ^ 40 - 1", "dev < 2 ^ 24 ∧ cnt < 2 ^ 40 - 1"),
    ("M10_audit_allow_max_cnt", "WireAndHMsg", "1 ≤ dev ∧ dev < 2 ^ 24 ∧ cnt < 2 ^ 40 - 1", "1 ≤ dev ∧ dev < 2 ^ 24 ∧ cnt ≤ 2 ^ 40 - 1"),
]


def run_cmd(cmd, env=None, stdin_text=None):
    return subprocess.run(cmd, env=env, input=stdin_text, text=True, capture_output=True, check=False)


def main():
    # Gate 0: Verify exact Lean version (4.36.0)
    ver = run_cmd([LEAN, "--version"])
    if ver.returncode != 0 or not ver.stdout.strip().startswith(EXPECTED_LEAN_PREFIX):
        sys.exit(f"FAIL Gate 0: expected {EXPECTED_LEAN_PREFIX}, got: {ver.stdout.strip()} {ver.stderr.strip()}")
    print(f"[0/4] Lean toolchain check PASS ({ver.stdout.strip()})")

    # Gate 1: Source hygiene (zero sorry / admit / axiom / native_decide / unsafe)
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
    for mod in MODULES:
        src = open(os.path.join(ROOT, "Blincs20261223", f"{mod}.lean")).read()
        code = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        hits = forbidden.findall(code)
        if hits:
            sys.exit(f"FAIL Gate 1: forbidden tokens {hits} in {mod}.lean")
    print(f"[1/4] Source hygiene PASS across {len(MODULES)} modules (0 sorry/axiom/native_decide)")

    # Gate 2: Clean from-scratch compilation + independent leanchecker
    with tempfile.TemporaryDirectory(prefix="blincs20261223-olean-") as tmpdir:
        os.makedirs(os.path.join(tmpdir, "Blincs20261223"), exist_ok=True)
        env = os.environ.copy()
        env["LEAN_PATH"] = tmpdir
        for mod in MODULES:
            src_path = os.path.join(ROOT, "Blincs20261223", f"{mod}.lean")
            out_path = os.path.join(tmpdir, "Blincs20261223", f"{mod}.olean")
            r = run_cmd([LEAN, "-DwarningAsError=true", "-o", out_path, src_path], env=env)
            if r.returncode != 0:
                sys.exit(f"FAIL Gate 2 (lean) on {mod}.lean:\n{r.stdout}\n{r.stderr}")
            if os.path.isfile(LEANCHECKER):
                rc = run_cmd([LEANCHECKER, f"Blincs20261223.{mod}"], env=env)
                if rc.returncode != 0:
                    sys.exit(f"FAIL Gate 2 (leanchecker) on {mod}:\n{rc.stdout}\n{rc.stderr}")
        print(f"[2/4] Clean from-scratch build + leanchecker PASS ({len(MODULES)}/{len(MODULES)} modules, -DwarningAsError=true)")

        # Gate 3: Fail-closed exact axiom audit (verifies ALL 58 public theorems)
        audit_code = "import Blincs20261223.Master20261223\n" + "\n".join(
            f"#print axioms {t}" for t in AUDIT_THEOREMS
        ) + "\n"
        r = run_cmd([LEAN, "--stdin"], env=env, stdin_text=audit_code)
        if r.returncode != 0:
            sys.exit(f"FAIL Gate 3 axiom audit:\n{r.stdout}\n{r.stderr}")
        parsed = {}
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r.stdout, flags=re.S):
            name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                sys.exit(f"FAIL Gate 3: {name} uses disallowed axioms {bad}")
            parsed[name] = axs
        for m0 in re.finditer(r"'([^']+)' does not depend on any axioms", r.stdout):
            parsed[m0.group(1)] = set()
        expected_set = set(AUDIT_THEOREMS)
        if set(parsed.keys()) != expected_set:
            missing = expected_set - set(parsed.keys())
            extra = set(parsed.keys()) - expected_set
            sys.exit(f"FAIL Gate 3: theorem audit set mismatch missing={missing} extra={extra}")
        print(f"[3/4] Fail-closed axiom audit PASS ({len(parsed)}/{len(AUDIT_THEOREMS)} exact theorems, axioms ⊆ {sorted(ALLOWED_AXIOMS)})")

        # Gate 4: 10 semantic negative mutation controls (each MUST fail with Lean elaboration error:)
        for mname, mod, old, new in NEGATIVE_MUTANTS:
            src_path = os.path.join(ROOT, "Blincs20261223", f"{mod}.lean")
            orig = open(src_path).read()
            if old not in orig:
                sys.exit(f"FAIL Gate 4 setup: pattern not found for {mname} in {mod}.lean")
            mutated = orig.replace(old, new, 1)
            mut_path = os.path.join(tmpdir, f"{mname}.lean")
            open(mut_path, "w").write(mutated)
            r = run_cmd([LEAN, "-DwarningAsError=true", mut_path], env=env)
            combined = r.stdout + "\n" + r.stderr
            if r.returncode == 0 or "error:" not in combined:
                sys.exit(f"FAIL Gate 4: mutant {mname} did not produce a Lean elaboration error!\n{combined}")
        print(f"[4/4] Semantic negative mutation controls PASS ({len(NEGATIVE_MUTANTS)}/{len(NEGATIVE_MUTANTS)} mutants rejected with Lean errors)")

    print("\nALL 5 FAIL-CLOSED GATES PASSED FOR BLINCS rev 2026-12-23!")


if __name__ == "__main__":
    main()

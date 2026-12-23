#!/usr/bin/env python3
"""Generate blincs_kat.json for rev 2026-12-23 and cross-check all 20 domain + 5 chunk KATs against stock b3sum."""
import hashlib, json, os, shutil, struct, subprocess, sys, tempfile
import blincs_ref as R


def b3sum_keyed_seek(key32: bytes, data: bytes, seek_bytes: int, out_len: int) -> bytes:
    """Invoke unmodified stock `b3sum --keyed --seek` (reads 32 B key from stdin, hashes file)."""
    with tempfile.NamedTemporaryFile(delete=False) as tf:
        tf.write(data)
        path = tf.name
    try:
        cmd = ["b3sum", "--keyed", "--no-names", "--length", str(out_len), "--seek", str(seek_bytes), path]
        out = subprocess.run(cmd, input=key32, stdout=subprocess.PIPE, check=True).stdout.decode().strip()
        return bytes.fromhex(out)
    finally:
        os.unlink(path)


def main() -> None:
    has_b3sum = shutil.which("b3sum") is not None

    # 1. Domain KATs (20: 18 structured + 2 raw keyed_hash)
    k_dom = bytes(range(32))
    k_msg = bytes(range(0x80, 0xA0))
    m3 = bytes([0x00, 0x80, 0xFF])
    in_map = {
        0: b"",
        4: bytes(range(0x04, 0x08)),
        16: bytes(range(0x10, 0x20)),
        20: bytes(range(0x14, 0x28)),
        32: bytes(range(0x20, 0x40)),
        36: bytes(range(0x24, 0x48)),
        48: bytes(range(0x30, 0x60)),
        64: bytes(range(0x40, 0x80)),
    }
    dom_specs = [
        ("WOTS_CHAIN", "l=1, h_l=8, tree=1000, leaf=123, c=42, step=2", R.t_wots_chain(1, (1000 << 8) | 123, 42, 2), 16, 16),
        ("WOTS_PRF", "l=1, h_l=8, tree=1000, leaf=123, pair=23", R.t_wots_prf(1, (1000 << 8) | 123, 23), 0, 32),
        ("WOTS_FOLD (quad)", "l=1, h_l=8, tree=1000, leaf=123, st=5", R.t_wots_fold(1, (1000 << 8) | 123, 5), 64, 16),
        ("WOTS_FOLD (tip)", "l=1, h_l=8, tree=1000, leaf=123, st=20", R.t_wots_fold(1, (1000 << 8) | 123, 20), 64, 16),
        ("FORS_FOLD", "J=0x12345678, st=2", R.t_fors_fold(0x12345678, 2), 64, 16),
        ("HT_NODE", "l=2, tree=0, h_l=14, h=4, u=500", R.t_ht_node(2, 0, 14, 4, 500), 32, 16),
        ("0x1:0 H_MSG_X", "dom=0x1, tag=0", R.t_kdf(0x1, 0), 64, 32),
        ("0x2:0 H_SALT_OUT", "dom=0x2, tag=0", R.t_kdf(0x2, 0), 64, 32),
        ("0x3:0 H_SALT_IN", "dom=0x3, tag=0", R.t_kdf(0x3, 0), 32, 32),
        ("0xC:0 K_MSG", "dom=0xC, tag=0", R.t_kdf(0xC, 0), 48, 32),
        ("0xE:0 SK_PRF", "dom=0xE, tag=0", R.t_kdf(0xE, 0), 36, 32),
        ("0xE:1 SK_TREE", "dom=0xE, tag=1", R.t_kdf(0xE, 1), 36, 32),
        ("0xE:2 AK (Appendix C)", "dom=0xE, tag=2", R.t_kdf(0xE, 2), 0, 32),
        ("0xE:3 AK_MASK (Appendix C)", "dom=0xE, tag=3", R.t_kdf(0xE, 3), 20, 32),
        ("0xE:4 PK_SEED", "dom=0xE, tag=4", R.t_kdf(0xE, 4), 4, 32),
        ("FORS_PRF", "J=0x12345678, i=5, pair=99", R.t_fors_prf(0x12345678, 5, 99), 0, 32),
        ("FORS_LEAF", "J=0x12345678, i=5, g=200", R.t_fors_leaf(0x12345678, 5, 200), 16, 16),
        ("FORS_NODE (4-ary)", "J=0x12345678, i=5, h=2, u=13", R.t_fors_node(0x12345678, 5, 2, 13), 64, 16),
    ]
    domain_kats = []
    for name, desc, t, in_len, out_len in dom_specs:
        out = R.thash_block(k_dom, in_map[in_len], t, out_len)
        if has_b3sum:
            got_b3 = b3sum_keyed_seek(k_dom, in_map[in_len], 64 * t, out_len)
            assert out == got_b3, f"b3sum mismatch on {name}: {out.hex()} != {got_b3.hex()}"
        domain_kats.append({
            "name": name, "desc": desc, "tweak_hex": f"0x{t:015x}",
            "in_len": in_len, "out_len": out_len, "out_hex": out.hex(),
        })
    h_salt_raw = R.keyed_hash(k_dom, m3)
    h_msg_raw = R.keyed_hash(k_msg, m3)
    if has_b3sum:
        assert h_salt_raw == b3sum_keyed_seek(k_dom, m3, 0, 32), "b3sum mismatch on raw H_SALT"
        assert h_msg_raw == b3sum_keyed_seek(k_msg, m3, 0, 32), "b3sum mismatch on raw H_MSG"
    domain_kats.append({
        "name": "raw H_SALT", "desc": "standard keyed", "tweak_hex": "0",
        "in_len": 3, "out_len": 32, "out_hex": h_salt_raw.hex(),
    })
    domain_kats.append({
        "name": "raw H_MSG", "desc": "standard keyed", "tweak_hex": "0",
        "in_len": 3, "out_len": 32, "out_hex": h_msg_raw.hex(),
    })

    # 2. Chunk-boundary KATs (5)
    chunk_kats = []
    for ln in (0, 64, 65, 1024, 1025):
        msg_c = bytes(i % 251 for i in range(ln))
        R.reset_comp_count()
        h = R.keyed_hash(k_dom, msg_c)
        if has_b3sum:
            assert h == b3sum_keyed_seek(k_dom, msg_c, 0, 32), f"b3sum chunk mismatch len={ln}"
        chunk_kats.append({"len": ln, "c_M": R.get_comp_count(), "out_hex": h.hex()})
    if has_b3sum:
        print("PASS stock b3sum cross-check: 20/20 domain + 5/5 chunk KATs matched bit-for-bit", file=sys.stderr)

    # 3. WOTS-MT CNS KAT
    cns_in = bytes.fromhex("00112233445566778899aabbccddeeff")
    wots_cns_kat = {"in_hex": cns_in.hex(), "digits": R.wots_mt_unrank(cns_in)}

    # 4. Core [9, 10, 14] KeyGen + 3 E2E vectors + 4 pruned cache cutoffs
    ms = bytes(range(0x2A, 0x4A))
    P, sk_tree, sk_prf = R.derive_shape_keys(ms, R.CORE_SHAPE)
    R.reset_comp_count()
    vk, cache0 = R.keygen(ms, R.CORE_SHAPE)
    kg_comps = R.get_comp_count()
    assert cache0.top_levels is not None
    print(f"Core [9,10,14] KeyGen: {kg_comps:,} comps, VK={vk.hex()}", file=sys.stderr)

    vec_specs = [
        ("vec0_empty", "", b"", bytes(range(0x35, 0x55))),
        ("vec1_ctx", "blincs-kat-ctx", b"BLINCS reference vectors", bytes(range(0x6A, 0x8A))),
        ("vec2_1025B", "", bytes([0xEE]) * 1025, bytes(range(0xA0, 0xC0))),
    ]
    core_e2e_kats = []
    for name, ctx_s, msg, opt in vec_specs:
        ctx = ctx_s.encode("ascii")
        R.reset_comp_count()
        sig, ctr, tr = R.sign_with_trace(
            ms, vk, opt, ctx, msg, cache=cache0, cached_keys=(P, sk_tree, sk_prf), verify_c3=False
        )
        sign_comps = R.get_comp_count()
        assert ctr == 0 and len(sig) == 6960
        R.reset_comp_count()
        assert R.verify_core(vk, bytes.fromhex(tr["X"]), sig)
        vc_comps = R.get_comp_count()
        R.reset_comp_count()
        assert R.verify(vk, ctx, msg, sig)
        v_comps = R.get_comp_count()
        print(f"  {name}: sign(pre-C3)={sign_comps:,}, verifyCore={vc_comps}, verify={v_comps}, J={tr['J']}", file=sys.stderr)
        entry = {
            "name": name, "ctx_ascii": ctx_s, "msg_len": len(msg), "opt_rand": opt.hex(),
            "sign_comps_cached_keys": sign_comps, "verify_core_comps": vc_comps, "verify_comps": v_comps,
            "sig_bytes": len(sig), "sig_blake3": R.blake3_hash(sig).hex(),
            "sig_sha256": hashlib.sha256(sig).hexdigest(),
        }
        entry.update(tr)
        core_e2e_kats.append(entry)

    # Pruned cache cutoffs on vec0
    opt0 = vec_specs[0][3]
    cache_sign_comps = {"h_min_0_cached_keys": core_e2e_kats[0]["sign_comps_cached_keys"]}
    for h_min in (1, 5, 7):
        pc = R.SubtreeCache(top_levels=cache0.top_levels, h_min=h_min)
        R.reset_comp_count()
        sp, _, _ = R.sign_with_trace(ms, vk, opt0, b"", b"", cache=pc, cached_keys=(P, sk_tree, sk_prf), verify_c3=False)
        c_hm = R.get_comp_count()
        assert R.blake3_hash(sp).hex() == core_e2e_kats[0]["sig_blake3"]
        cache_sign_comps[f"h_min_{h_min}_cached_keys"] = c_hm
        print(f"  cache h_min={h_min}: sign(pre-C3)={c_hm:,}", file=sys.stderr)

    core_shared = {
        "master_seed": ms.hex(), "P": P.hex(), "sk_tree": sk_tree.hex(), "sk_prf": sk_prf.hex(),
        "root": vk[32:48].hex(), "shape4": vk[48:52].hex(), "vk": vk.hex(),
        "l2_leaf0": cache0.top_levels[0][0].hex(), "l2_leaf1": cache0.top_levels[0][1].hex(),
        "keygen_comps": kg_comps, "cache_sign_comps_vec0": cache_sign_comps,
    }

    # 6. Annex A-C KATs (7)
    opt1 = vec_specs[1][3]
    msg1 = b"BLINCS reference vectors"
    ctx1 = "blincs-kat-ctx"
    vk_cache = {R.CORE_SHAPE.heights: (vk, cache0)}

    def get_vk(sh):
        if sh.heights not in vk_cache:
            vk_cache[sh.heights] = R.keygen(ms, sh)
        return vk_cache[sh.heights]

    annex_specs = [
        ("annexA_utxo_h8", [8], "", None, 0, 0, True),
        ("annexA_r1cs_7_14", [7, 14], "", None, 0, 0, True),
        ("annexB_epoch_6_4", [6, 4], ctx1, 5, 0, 0, True),
        ("annexB_epoch_19_14", [19, 14], ctx1, 8234, 0, 0, False),
        ("annexC_audited_core", [9, 10, 14], ctx1, None, 0x123456, 7, True),
        ("annexBC_epoch_audited", [6, 4], ctx1, 5, 0x123456, 7, True),
        ("annexA_h40_8_8_10_14", [8, 8, 10, 14], "", None, 0, 0, True),
    ]
    annex_kats = []
    for name, hs, ctx_a, ep, dev, cnt, do_sig in annex_specs:
        sh = R.VKShape(tuple(hs))
        vk_a, c_a = get_vk(sh)
        P_a, _, sk_prf_a = R.derive_shape_keys(ms, sh)
        rec = {
            "name": name, "heights": hs, "shape4_hex": sh.pack_bytes().hex(),
            "ctx_ascii": ctx_a, "vk_hex": vk_a.hex(),
        }
        if ep is not None:
            rec["active_epoch"] = ep
        if dev != 0:
            rec["device_id"] = dev
            rec["count"] = cnt
            rec["ak_hex"] = R.derive_audit_key(sk_prf_a).hex()
        if not do_sig:
            _, _, out32 = R.hedged_prf(sk_prf_a, opt1, b"\x00" * 8 + R.ctx_frame(ctx_a.encode("ascii"), msg1))
            r0 = struct.unpack("<I", out32[28:32])[0]
            _, d32 = R.h_msg_prepare(P_a, vk_a[32:48], sh, out32[:28], ctx_a.encode("ascii"), msg1)
            ctr = 0
            while True:
                r32 = out32[:28] + struct.pack("<I", r0 ^ ctr)
                x32 = R.h_msg_finalize(P_a, d32, r32)
                _, J = R.parse_digest(sh, x32)
                if (J >> sh.heights[0]) == ep:
                    break
                ctr += 1
            rec.update({"grind_ctr": ctr, "R_hex": r32.hex(), "X_hex": x32.hex(), "J": J})
            print(f"  {name}: grind_ctr={ctr}, J={J}", file=sys.stderr)
        else:
            ep_c = R.SubtreeCache(top_levels=c_a.top_levels, h_min=0, active_epoch=ep)
            R.reset_comp_count()
            sig_a, ctr_a, tr_a = R.sign_with_trace(
                ms, vk_a, opt1, ctx_a.encode("ascii"), msg1, cache=ep_c, device_id=dev, count=cnt, verify_c3=False
            )
            sc_a = R.get_comp_count()
            R.reset_comp_count()
            assert R.verify(vk_a, ctx_a.encode("ascii"), msg1, sig_a, allow_custom_shapes=(sh != R.CORE_SHAPE))
            vc_a = R.get_comp_count()
            rec.update({
                "grind_ctr": ctr_a, "R_hex": tr_a["R"], "X_hex": tr_a["X"], "J": tr_a["J"],
                "sig_bytes": len(sig_a), "verify_comps": vc_a,
                "sig_blake3": R.blake3_hash(sig_a).hex(), "sig_sha256": hashlib.sha256(sig_a).hexdigest(),
            })
            print(f"  {name}: len={len(sig_a)}, ctr={ctr_a}, verify={vc_a}, sign(pre-C3+derive)={sc_a:,}", file=sys.stderr)
        annex_kats.append(rec)

    reject_shapes = [
        {"shape4_hex": "268a0304", "reason": "reserved bit 26 set on Core header"},
        {"shape4_hex": "1c000000", "reason": "H = 7 < 8 ([7])"},
        {"shape4_hex": "51150000", "reason": "H = 41 > 40 ([20, 21])"},
        {"shape4_hex": "01080000", "reason": "active h_0 = 0 ([0, 8])"},
        {"shape4_hex": "a4000000", "reason": "h_0 = 41 > 40 ([41])"},
        {"shape4_hex": "20080000", "reason": "unused h_1 = 8 nonzero for d = 1"},
    ]

    kat = {
        "suite": "BLINCS",
        "revision": "2026-12-23",
        "domain_kats": domain_kats,
        "chunk_kats": chunk_kats,
        "wots_mt_cns_kat": wots_cns_kat,
        "core_shared": core_shared,
        "core_e2e_kats": core_e2e_kats,
        "annex_kats": annex_kats,
        "reject_shapes": reject_shapes,
    }
    out_path = sys.argv[1] if len(sys.argv) > 1 else "blincs_kat.json"
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(kat, fh, indent=2)
        fh.write("\n")
    print(f"Wrote {out_path}", file=sys.stderr)


if __name__ == "__main__":
    main()

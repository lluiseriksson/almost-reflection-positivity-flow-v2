"""
Pytest verification suite for ARR-2026-6GVNY9YDSY8V9B86 Version 2.
Runs under `pytest -v -W error` with zero floating-point arithmetic.
"""

from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_guard():
    res = vzf.ast_zero_float_audit([
        REPO_ROOT / "src" / "verify_zero_float.py",
        REPO_ROOT / "tests" / "test_almost_rp_flow.py",
    ])
    assert res["violations"] == 0
    assert len(res["checked_files"]) == 2


def test_suite1_rp_algebra_and_spatial_preservation():
    res = vzf.verify_suite1_rp_algebra_and_spatial()
    assert res["status"] == "PASS"
    assert res["symbolic_expKernel_M_checked"] == [2, 3, 4]


def test_suite2_time_crossing_breakdown_and_witnesses():
    res = vzf.verify_suite2_time_crossing_breakdown()
    assert res["status"] == "PASS"
    assert res["witness_M2_expKernel"]["pre_flow"] == "9/8"
    assert res["witness_M2_expKernel"]["post_flow"] == "-25/16"
    assert res["witness_M2_ultralocal_post"] == "-1/4"
    assert res["witness_M3_periodic_wrap"]["neumann"] == "0"
    assert res["witness_M3_periodic_wrap"]["periodic"] == "-1/4"
    assert res["witness_M3_R2_transition"]["m1"] == "961/512"
    assert res["witness_M3_R2_transition"]["m2"] == "-9/4"


def test_suite3_discrete_heat_kernel_chernoff_gaussian():
    res = vzf.verify_suite3_chernoff_and_gaussian()
    assert res["status"] == "PASS"
    assert res["localization_grid_rows"] == 35


def test_suite4_spectral_gap_distortion_and_ghosts():
    res = vzf.verify_suite4_spectral_gap_and_ghosts()
    assert res["status"] == "PASS"
    assert res["safe_regime"]["ratio"] == "5/6"
    assert res["tachyonic_regime"]["ratio"] == "4/3"
    assert res["ghost_regime"]["norm"] == "-1/8"


def test_suite5_version_one_defect_audit():
    res = vzf.verify_suite5_version_one_defects()
    assert res["status"] == "PASS"
    assert res["defectC_correlated_var"] == "1"


def test_full_run_writes_summary_json():
    summary = vzf.run_all()
    assert summary["paper_id"] == "ARR-2026-6GVNY9YDSY8V9B86"
    assert (REPO_ROOT / "data" / "verification_summary.json").exists()

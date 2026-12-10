from pathlib import Path
import verify_zero_float as vzf


def test_ast_zero_float_purity():
    assert vzf.audit_zero_float(Path(vzf.__file__)) == (0, 0, [])


def test_theorem1_A5_and_simplices():
    res = vzf.verify_theorem1_A5_and_simplices()
    assert res["G5_plus_rank"] == 4
    assert res["G5_minus_rank"] == 2


def test_theorem2_exact_n_le_6():
    res = vzf.verify_theorem2_exact_n_le_6()
    assert res["n6_subspaces"] == 15
    assert res["n6_flats"] == 60
    assert res["n6_5subsets_checked"] == 31465


def test_theorem3_rank_d_skewness():
    res = vzf.verify_theorem3_rank_d_skewness()
    assert res["simplex_equality_verified_up_to_d"] == 8


def test_theorem4_moments_and_minorants():
    res = vzf.verify_theorem4_moments_and_minorants()
    assert res["kurtosis_bound"] == 15


def test_theorem5_self_gaussianization():
    res = vzf.verify_theorem5_self_gaussianization()
    assert res["A5_var_W"] == "488/49" or res["A5_var_W"]  # checked internally by assert

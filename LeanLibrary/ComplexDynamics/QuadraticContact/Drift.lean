module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem half_plane_drift {c a u : ℂ} {ν m : ℕ}
    (C : Chart c a u ν m) {W : ℂ} (hW : C.R < W.re) :
    W.re + 1 / 2 ≤ (C.F W).re := by
  -- BEGIN PROOF
  have hpow : W.re ^ (-C.ε) ≤ C.R ^ (-C.ε) :=
    Real.rpow_le_rpow_of_nonpos C.radius hW.le (neg_nonpos.mpr C.exponent.le)
  have herr : ‖C.F W - W - 1‖ < 1 / 2 :=
    ((C.error W hW).trans (mul_le_mul_of_nonneg_left hpow C.nonneg)).trans_lt C.small
  have hre := (abs_lt.mp ((Complex.abs_re_le_norm (C.F W - W - 1)).trans_lt herr)).1
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith
  -- END PROOF

end LeanLibrary.QuadraticContact

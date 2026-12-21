module

public import LeanLibrary.ComplexDynamics.PetalPullback.Defs

public section

namespace LeanLibrary.PetalPullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit

theorem bounded_step {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) {z : ℂ}
    (hz : z ∈ halfDomain C.R) : dist (C.F z) z < 2 := by
  -- BEGIN PROOF
  have hpow : z.re ^ (-C.ε) ≤ C.R ^ (-C.ε) :=
    Real.rpow_le_rpow_of_nonpos C.radius (le_of_lt (show C.R < z.re from hz))
      (neg_nonpos.mpr C.exponent.le)
  have he : ‖C.F z - z - 1‖ < 1 / 2 :=
    ((C.error z hz).trans (mul_le_mul_of_nonneg_left hpow C.nonneg)).trans_lt C.small
  rw [dist_eq_norm]
  calc
    ‖C.F z - z‖ = ‖(C.F z - z - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖C.F z - z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 2 := by rw [norm_one]; linarith
  -- END PROOF

end LeanLibrary.PetalPullback

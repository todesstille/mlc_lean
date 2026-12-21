module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer

theorem collar_inclusion {c : ℂ} {U : Set ℂ} {g : ℂ → ℂ} {T : ℝ}
    (h : ExternalSeries c g) (hb : ∀ z ∈ puncturedBall, ‖externalPoint g z‖ ≤ 4 * Real.exp (depth z))
    (ht : ∀ w : ℂ, ‖w‖ ≤ 4 * Real.exp 1 → potential c w < T → w ∈ U) :
    MapsTo (externalPoint g) (collar (min T 1)) U := by
  -- BEGIN PROOF
  intro z hz
  have hT := hz.2.trans_le (min_le_left T 1)
  have h1 := hz.2.trans_le (min_le_right T 1)
  apply ht
  · exact (hb z hz.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1.le) (by norm_num))
  · rw [exact_potential h hz.1]
    exact hT
  -- END PROOF

end LeanLibrary.ExteriorCollar

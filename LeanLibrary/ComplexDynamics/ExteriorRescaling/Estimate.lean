module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale

theorem rescale_bound {g : ℂ → ℂ} {c z w : ℂ} {B M : ℝ} (h : ExternalSeries c g)
    (hd : rescaledArg z w ∈ puncturedBall) (he : depth (rescaledArg z w) = depth z * w.re)
    (hb : depth z ≤ B) (hB : 0 ≤ B) (hw : w ∈ rightPlane) (hm : w.re ≤ M) :
    ‖rescale g z w‖ ≤ 4 * Real.exp (B*M) := by
  -- BEGIN PROOF
  have hRe : 0 ≤ w.re := (show 0 < w.re from hw).le
  have hd' := collar_bound h hd (depth_radius hd)
  rw [he] at hd'
  exact hd'.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul hb hm hRe hB)) (by norm_num))
  -- END PROOF

end LeanLibrary.ExteriorRescaling

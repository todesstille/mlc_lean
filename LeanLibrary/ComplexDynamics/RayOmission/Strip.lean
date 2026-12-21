module

public import LeanLibrary.ComplexDynamics.RayOmission.Defs

public section

namespace LeanLibrary.RayOmission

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
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk

theorem probe_strip {w : ℂ} {D t : ℝ} (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1)
    (hw : w ∈ unitBall) :
    -Real.pi < (-(t : ℂ) * probeMap D w).im ∧ (-(t : ℂ) * probeMap D w).im ≤ Real.pi := by
  -- BEGIN PROOF
  have hn : ‖-(t : ℂ) * probeMap D w‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left (probe_range hd hw).2 ht).trans hs
  have hi := (Complex.abs_im_le_norm (-(t : ℂ) * probeMap D w)).trans_lt hn
  obtain ⟨hl, hu⟩ := abs_lt.mp hi
  exact ⟨by linarith [Real.one_le_pi_div_two], by linarith [Real.one_le_pi_div_two]⟩
  -- END PROOF

end LeanLibrary.RayOmission

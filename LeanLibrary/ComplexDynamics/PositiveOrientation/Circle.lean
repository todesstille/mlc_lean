module

public import LeanLibrary.ComplexDynamics.PositiveOrientation.Defs

public section

namespace LeanLibrary.PositiveOrientation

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
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity

theorem base_in_circle {r : ℝ} (hr : 0 < r) (w : puncturedPlane) :
    circleBase r w ∈ sphere (0 : ℂ) r := by
  -- BEGIN PROOF
  have hn : (w : ℂ) ≠ 0 := fun he ↦ w.property (mem_singleton_iff.mpr he)
  have hp := norm_pos_iff.mpr hn
  rw [mem_sphere, dist_zero_right, circleBase, rayPath]
  change ‖(((1 - 0) * r / ‖(w : ℂ)‖ + 0 : ℝ) : ℂ) * (w : ℂ)‖ = r
  rw [sub_zero, one_mul, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hp), div_mul_cancel₀ _ hp.ne']
  -- END PROOF

end LeanLibrary.PositiveOrientation

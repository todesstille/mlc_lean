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

theorem ray_nonzero {r : ℝ} (hr : 0 < r) (p : unitInterval × puncturedPlane) :
    rayPath r p ≠ 0 := by
  -- BEGIN PROOF
  have hn : (p.2 : ℂ) ≠ 0 := p.2.property
  have hn' := norm_pos_iff.mpr hn
  have ht₀ := p.1.property.1
  have ht₁ := p.1.property.2
  have hp : 0 < (1 - p.1.val) * r / ‖p.2.val‖ + p.1.val := by
    rcases ht₀.eq_or_lt with he | he
    · simpa only [← he, sub_zero, one_mul, add_zero] using div_pos hr hn'
    · exact add_pos_of_nonneg_of_pos
        (div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) hr.le) hn'.le) he
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hn
  -- END PROOF

end LeanLibrary.PositiveOrientation

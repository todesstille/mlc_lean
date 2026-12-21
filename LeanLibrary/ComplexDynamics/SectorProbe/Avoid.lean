module

public import LeanLibrary.ComplexDynamics.SectorProbe.Defs

public section

namespace LeanLibrary.SectorProbe

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization

theorem ray_avoids {g : ℂ → ℂ} {c x u w : ℂ} (h : RayEnd c g u x)
    (hw : ‖w‖ = 1) (hn : u ≠ w) {t : ℝ} (ht : 0 < t) :
    dynRay g w t ∈ offRay g u x := by
  -- BEGIN PROOF
  intro s hzero
  have hwArg := (ray_arg hw ht).1
  by_cases hs0 : s = 0
  · subst s
    simp [rayDifference, (numerator_values h).1, (radius_ends u).1] at hzero
  by_cases hs1 : s = 1
  · subst s
    rw [ray_difference_end h] at hzero
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
    have he : x = dynRay g w t := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hu0)
    have hfilled : dynRay g w t ∈ filled c := he ▸ end_inside h
    exact (outside_iff.mp (external_maps h.chart.toExternalSeries hwArg)) hfilled
  have hsArg := radius_nonzero h.unit hs0
  obtain ⟨huArg, hinner, _⟩ := value_inner h hs1 hsArg
  change closedNumerator g u x s - radiusArg u s * dynRay g w t = 0 at hzero
  have hval : closedValue g u x s = dynRay g w t :=
    (div_eq_iff hsArg).mpr ((sub_eq_zero.mp hzero).trans (mul_comm _ _))
  rw [hinner, dynRay] at hval
  have hArg := h.chart.bijective.injOn huArg hwArg hval
  have hnorm : ‖radiusPoint w t‖ = Real.exp (-t) := by
    rw [radiusPoint, norm_mul, hw, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hscale : s.val = Real.exp (-t) :=
    (radius_norm h.unit s).symm.trans ((congrArg norm hArg).trans hnorm)
  rw [radiusArg, radiusPoint, hscale, mul_comm w] at hArg
  exact hn (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hArg)
  -- END PROOF

end LeanLibrary.SectorProbe

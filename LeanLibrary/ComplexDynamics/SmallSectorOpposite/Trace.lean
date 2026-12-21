module

public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Defs

public section

namespace LeanLibrary.SmallSectorOpposite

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
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors

theorem ray_trace {g : ℂ → ℂ} {c x u y : ℂ} (h : RayEnd c g u x)
    (hy : y ∉ offRay g u x) : y = x ∨ ∃ t : ℝ, 0 < t ∧ y = dynRay g u t := by
  -- BEGIN PROOF
  classical
  change ¬ ∀ s, rayDifference g u x y s ≠ 0 at hy
  push Not at hy
  obtain ⟨s, hs⟩ := hy
  have hs0 : s ≠ 0 := by
    intro hzero
    subst s
    exact one_ne_zero ((difference_path h y).2.symm.trans hs)
  by_cases hs1 : s = 1
  · subst s
    rw [ray_difference_end h] at hs
    have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
    exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hu)).symm
  · have hpos : 0 < s.val := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hs0)
    have hlt : s.val < 1 := unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hs1)
    refine Or.inr ⟨-Real.log s.val, neg_pos.mpr (Real.log_neg hpos hlt), ?_⟩
    rw [rayDifference, (numerator_values h).2.2 s hs1, ray_as_radius g u hpos h.unit] at hs
    exact (mul_left_cancel₀ (radius_nonzero h.unit hs0) (sub_eq_zero.mp hs)).symm
  -- END PROOF

end LeanLibrary.SmallSectorOpposite

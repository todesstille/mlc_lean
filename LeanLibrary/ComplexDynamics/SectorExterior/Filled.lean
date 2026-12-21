module

public import LeanLibrary.ComplexDynamics.SectorExterior.Defs

public section

namespace LeanLibrary.SectorExterior

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer

theorem filled_off_ray {g : ℂ → ℂ} {c x u y : ℂ} (h : RayEnd c g u x)
    (hy : y ∈ filled c) (hne : y ≠ x) : y ∈ offRay g u x := by
  -- BEGIN PROOF
  intro s
  by_cases hs : s = 0
  · subst s
    rw [rayDifference, (numerator_values h).1, (radius_ends u).1, zero_mul, sub_zero]
    exact one_ne_zero
  · have hr := radius_nonzero h.unit hs
    by_cases h1 : s = 1
    · subst s
      rw [ray_difference_end h y]
      have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
      exact mul_ne_zero hu (sub_ne_zero.mpr hne.symm)
    · intro he
      have hclosed : closedValue g u x s = y := by
        apply (div_eq_iff hr).mpr
        rw [mul_comm y]
        exact sub_eq_zero.mp he
      have hout := (value_inner h h1 hr).2.2
      rw [hclosed] at hout
      exact (outside_iff.mp hout) hy
  -- END PROOF

end LeanLibrary.SectorExterior

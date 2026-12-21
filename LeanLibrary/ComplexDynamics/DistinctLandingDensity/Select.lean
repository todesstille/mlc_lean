module

public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Defs

public section

namespace LeanLibrary.DistinctLandingDensity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.RayAccumulation LeanLibrary.PrimaryRayPeriod

theorem select_other {P : ℝ → Prop} {q r : ℚ} {g : ℂ → ℂ} {c x : ℂ} {n : ℕ}
    (h : ExteriorChart c g) (hq : P (q : ℝ)) (hr : P (r : ℝ))
    (he : squareIter n (direction r) = -squareIter n (direction q))
    (ho : ∀ a ∈ allAccess g ((quadraticMap c)^[n] x), ∀ b ∈ allAccess g ((quadraticMap c)^[n] x), a ≠ -b)
    (hf : ∀ u, RayEnd c g u x → squareIter n u ∈ allAccess g ((quadraticMap c)^[n] x)) :
    ∃ t : ℚ, P (t : ℝ) ∧ ∃ y, x ≠ y ∧ RayEnd c g (direction t) y := by
  -- BEGIN PROOF
  obtain ⟨y, hy, _⟩ := rational_landing h.toExternalSeries q
  obtain ⟨z, hz, _⟩ := rational_landing h.toExternalSeries r
  have hqEnd : RayEnd c g (direction (q : ℝ)) y := ⟨h, direction_norm _, hy⟩
  have hrEnd : RayEnd c g (direction (r : ℝ)) z := ⟨h, direction_norm _, hz⟩
  by_cases hxy : x = y
  · by_cases hxz : x = z
    · subst y
      subst z
      exact (ho _ (hf _ hrEnd) _ (hf _ hqEnd) he).elim
    · exact ⟨r, hr, z, hxz, hrEnd⟩
  · exact ⟨q, hq, y, hxy, hqEnd⟩
  -- END PROOF

end LeanLibrary.DistinctLandingDensity

module

public import LeanLibrary.ComplexDynamics.TurnFactorization.Defs

public section

namespace LeanLibrary.TurnFactorization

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

theorem lift_avoidance {A B D : unitInterval → ℂ} (h : ∀ s, D (s*s) = A s * B s)
    (hs : ∀ t : unitInterval, ∃ s, s*s = t) :
    (∀ s, D s ≠ 0) ↔ (∀ s, A s ≠ 0) ∧ (∀ s, B s ≠ 0) := by
  -- BEGIN PROOF
  constructor
  · intro hD
    have hprod (s : unitInterval) : A s * B s ≠ 0 := h s ▸ hD (s * s)
    exact ⟨fun s ha => hprod s (by rw [ha, zero_mul]),
      fun s hb => hprod s (by rw [hb, mul_zero])⟩
  · rintro ⟨ha, hb⟩ t
    obtain ⟨s, rfl⟩ := hs t
    rw [h]
    exact mul_ne_zero (ha s) (hb s)
  -- END PROOF

end LeanLibrary.TurnFactorization

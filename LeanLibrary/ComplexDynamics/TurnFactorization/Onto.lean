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

theorem square_interval_onto (t : unitInterval) : ∃ s : unitInterval, s*s = t := by
  -- BEGIN PROOF
  have hs : Real.sqrt t.val ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt t.property.2
  refine ⟨⟨Real.sqrt t.val, Real.sqrt_nonneg _, hs⟩, ?_⟩
  apply Subtype.ext
  change Real.sqrt t.val * Real.sqrt t.val = t.val
  rw [← pow_two, Real.sq_sqrt t.property.1]
  -- END PROOF

end LeanLibrary.TurnFactorization

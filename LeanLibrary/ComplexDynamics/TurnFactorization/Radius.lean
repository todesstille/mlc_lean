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

theorem radius_square (u : ℂ) (s : unitInterval) :
    radiusArg (u^2) (s*s) = radiusArg u s ^ 2 ∧ (s ≠ 1 → s*s ≠ 1) := by
  -- BEGIN PROOF
  constructor
  · change ((s.val * s.val : ℝ) : ℂ) * u^2 = ((s.val : ℂ) * u)^2
    rw [Complex.ofReal_mul]
    ring
  · intro hs he
    have hlt : s.val < 1 := lt_of_le_of_ne s.property.2 fun hv => hs (Subtype.ext hv)
    have hmul := mul_lt_one_of_nonneg_of_lt_one_left s.property.1 hlt s.property.2
    have he' : s.val * s.val = 1 := congrArg Subtype.val he
    rw [he'] at hmul
    exact (lt_irrefl 1) hmul
  -- END PROOF

end LeanLibrary.TurnFactorization

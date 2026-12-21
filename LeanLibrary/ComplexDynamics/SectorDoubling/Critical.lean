module

public import LeanLibrary.ComplexDynamics.SectorDoubling.Defs

public section

namespace LeanLibrary.SectorDoubling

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

theorem zero_off {g : ℂ → ℂ} {c x u v : ℂ} (h : LandingPair c g x u v) :
    (0:ℂ) ∈ offPair g u v x ∧ -(0:ℂ) ∈ offPair g u v x := by
  -- BEGIN PROOF
  have hz := filled_off_pair h.left h.right (critical_filled h.parameter) h.nonzero.symm
  exact ⟨hz, by simpa only [neg_zero] using hz⟩
  -- END PROOF

end LeanLibrary.SectorDoubling

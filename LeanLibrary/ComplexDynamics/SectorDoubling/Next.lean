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

theorem next_endpoint {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x)
    (hc : c ∈ mandelbrotSet) : RayEnd c g (u^2) (quadraticMap c x) := by
  -- BEGIN PROOF
  have ha : u ^ 2 ∈ allAccess g (quadraticMap c x) := by
    simpa only [squareIter, pow_one, iterate_one] using access_after h hc 1
  exact ⟨h.chart, ha.1, ha.2⟩
  -- END PROOF

end LeanLibrary.SectorDoubling

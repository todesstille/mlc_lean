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

theorem double_separation {g : ℂ → ℂ} {c x u v y : ℂ} (h : LandingPair c g x u v)
    (k : LandingPair c g (quadraticMap c x) (u^2) (v^2)) (hy : y ∈ offPair g u v x)
    (hn : -y ∈ offPair g u v x) :
    separation g (u^2) (v^2) (quadraticMap c x) (quadraticMap c y) =
      separation g u v x y + separation g u v x (-y) := by
  -- BEGIN PROOF
  unfold separation
  rw [turn_doubled h.left k.left hy.1 hn.1, turn_doubled h.right k.right hy.2 hn.2]
  ring
  -- END PROOF

end LeanLibrary.SectorDoubling

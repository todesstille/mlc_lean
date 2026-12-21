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

theorem double_domain {g : ℂ → ℂ} {c x u v : ℂ} (h : LandingPair c g x u v)
    (k : LandingPair c g (quadraticMap c x) (u^2) (v^2)) (y : ℂ) :
    quadraticMap c y ∈ offPair g (u^2) (v^2) (quadraticMap c x) ↔
      y ∈ offPair g u v x ∧ -y ∈ offPair g u v x := by
  -- BEGIN PROOF
  simp only [offPair, mem_inter_iff, off_doubled h.left k.left y, off_doubled h.right k.right y]
  tauto
  -- END PROOF

end LeanLibrary.SectorDoubling

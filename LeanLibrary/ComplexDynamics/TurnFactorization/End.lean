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

theorem end_factor {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x) (k : RayEnd c g (u^2) (quadraticMap c x))
    (y : ℂ) :
    rayDifference g (u^2) (quadraticMap c x) (quadraticMap c y) 1 =
    rayDifference g u x y 1 * rayDifference g u x (-y) 1 := by
  -- BEGIN PROOF
  rw [ray_difference_end k, ray_difference_end h y, ray_difference_end h (-y)]
  simp only [quadraticMap_def]
  ring
  -- END PROOF

end LeanLibrary.TurnFactorization

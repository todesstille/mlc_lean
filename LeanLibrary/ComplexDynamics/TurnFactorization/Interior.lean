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

theorem interior_factor {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x) (k : RayEnd c g (u^2) (quadraticMap c x))
    (y : ℂ) {s : unitInterval} (hs : s ≠ 1) (ht : s*s ≠ 1)
    (he : radiusArg (u^2) (s*s) = radiusArg u s ^ 2) :
    rayDifference g (u^2) (quadraticMap c x) (quadraticMap c y) (s*s) =
    rayDifference g u x y s * rayDifference g u x (-y) s := by
  -- BEGIN PROOF
  have hg := h.chart.equation (radiusArg u s) (radius_inside hs (radius_norm h.unit s))
  simp only [rayDifference, (numerator_values k).2.2 (s*s) ht,
    (numerator_values h).2.2 s hs, he]
  rw [quadraticMap_def]
  linear_combination -hg
  -- END PROOF

end LeanLibrary.TurnFactorization

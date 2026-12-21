module

public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Defs

public section

namespace LeanLibrary.UnitFractionSectors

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
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait

theorem edge_balance {p : ℕ} {rev : Bool} (he : edgeAt p rev p = edgeAt p rev 0) (f : ℂ → ℝ) :
    ∑ i ∈ Finset.range p, (f (startEdge p rev i) - f (endEdge p rev i)) = 0 := by
  -- BEGIN PROOF
  have hs : (∑ i ∈ Finset.range p, f (edgeAt p rev (i + 1))) =
      ∑ i ∈ Finset.range p, f (edgeAt p rev i) := by
    have ht := Finset.sum_range_sub (fun i => f (edgeAt p rev i)) p
    simp only [Finset.sum_sub_distrib, he, sub_self] at ht
    exact sub_eq_zero.mp ht
  cases rev <;> simp [startEdge, endEdge, Finset.sum_sub_distrib, hs]
  -- END PROOF

end LeanLibrary.UnitFractionSectors

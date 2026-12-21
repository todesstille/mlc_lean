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

theorem edge_close {p : ℕ} {rev : Bool} (hp : 1 < p) (hc : edgeAt p rev p = edgeAt p rev 0)
    (he : ∀ i, edgeAt p rev (i+1) = (edgeAt p rev i)^2) :
    startEdge p rev 0 = (startEdge p rev (p-1))^2 ∧
    endEdge p rev 0 = (endEdge p rev (p-1))^2 := by
  -- BEGIN PROOF
  have hs : p - 1 + 1 = p := by omega
  have hw := he (p - 1)
  rw [hs, hc] at hw
  have hw' : edgeAt p rev 1 = (edgeAt p rev (p - 1 + 1))^2 := by
    rw [hs, hc]
    exact he 0
  cases rev
  · exact ⟨hw, hw'⟩
  · exact ⟨hw', hw⟩
  -- END PROOF

end LeanLibrary.UnitFractionSectors

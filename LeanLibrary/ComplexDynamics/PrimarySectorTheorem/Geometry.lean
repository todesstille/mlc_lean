module

public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Defs

public section

namespace LeanLibrary.PrimarySectorTheorem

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
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence

theorem sector_geometry {g : ℂ → ℂ} {c u v x : ℂ} (h : LandingPair c g x u v)
    (ha : ∃ a b : ℝ, a < b ∧ b < a+1 ∧ direction a = u ∧ direction b = v) :
    IsConnected (raySector g x u v) ∧ IsOpen (raySector g x u v) ∧
    frontier (raySector g x u v) =
      insert x (dynRay g u '' Ioi 0 ∪ dynRay g v '' Ioi 0) := by
  -- BEGIN PROOF
  obtain ⟨a, b, hab, hb, rfl, rfl⟩ := ha
  exact ⟨sector_connected h hab hb, sector_is_open h,
    (sector_frontier h hab hb).trans (trace_pair h)⟩
  -- END PROOF

end LeanLibrary.PrimarySectorTheorem

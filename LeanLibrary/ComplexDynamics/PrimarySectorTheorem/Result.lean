module

public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Choose
public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Read
public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Extend
public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Pair
public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Angles
public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Geometry

public section
noncomputable section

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

variable {p : ℕ} {rev : Bool} {H : Set ℂ} {c : ℂ}

theorem primary_cycle (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) :
    SectorCycle c (seriesAt c) (alphaPoint c) p (startEdge p rev) (endEdge p rev)
      (sectorWidth p) := by
  obtain ⟨hm,hx,hn,he⟩ := read_side h hc
  exact unit_fraction_cycle hp hx (read_pair hm hx hn (read_end hp he))

theorem primary_sector_geometry (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) (i : ℕ) (hi : i < p) :
    IsConnected (primarySector p rev c i) ∧ IsOpen (primarySector p rev c i) ∧
    frontier (primarySector p rev c i) = insert (alphaPoint c)
      (dynRay (seriesAt c) (startEdge p rev i) '' Ioi 0 ∪
        dynRay (seriesAt c) (endEdge p rev i) '' Ioi 0) :=
  sector_geometry ((primary_cycle hp h hc).data i hi) (edge_angles hp hi rev)

theorem primary_sectors (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) :
    (0:ℂ) ∈ primarySector p rev c (p-1) ∧ c ∈ primarySector p rev c 0 ∧
    (∀ i, i+1 < p → ConformalStep c (primarySector p rev c i) (primarySector p rev c (i+1))) ∧
    (∀ i < p, (quadraticMap c)^[i] c ∈ primarySector p rev c i) ∧
    (∀ y ∈ filled c, y ≠ alphaPoint c → ∃! i, i < p ∧ y ∈ primarySector p rev c i) := by
  have k := primary_cycle hp h hc
  exact ⟨(cycle_start k).1,(cycle_start k).2,fun _ hi => cycle_step k hi,first_pass k,
    fun _ hy hn => unique_filled_sector k.toSectorFan hy hn⟩

end LeanLibrary.PrimarySectorTheorem

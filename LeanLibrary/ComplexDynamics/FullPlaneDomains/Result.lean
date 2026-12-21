module

public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Rank
public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Unbounded
public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Inside
public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Touch
public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Separate
public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Component

public section
noncomputable section

namespace LeanLibrary.FullPlaneDomains

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage
open LeanLibrary.UnivalentCollar
open LeanLibrary.OrbitCut
open LeanLibrary.RepellingDisk
open LeanLibrary.SheetNeighborhood
open LeanLibrary.SheetTarget
open LeanLibrary.StrictCollar
open LeanLibrary.FilledCollar
open LeanLibrary.ParameterRayCuts

theorem full_component {D : Set ℂ} {x : ℂ} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hf : filledHull D ⊆ D) (hx : x ∈ D) :
    FullDomain (connectedComponentIn D x) :=
  ⟨ho.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx,
    hb.subset (connectedComponentIn_subset _ _),
    component_full ho hf (fun _ hy => component_hits_exterior ho hb hy)
      (fun _ hn => avoid_component ho hn)⟩

theorem hull_domain {L : Set ℂ} {x : ℂ} (hl : IsCompact L)
    (hx : x ∈ interior (filledHull L)) :
    FullDomain (connectedComponentIn (interior (filledHull L)) x) := by
  have hb : Bornology.IsBounded (interior (filledHull L)) :=
    (compact_hull hl).isBounded.subset interior_subset
  exact full_component isOpen_interior hb
    (interior_full (isConnected_compl_filledHull plane_rank hl.isBounded)
      (unbounded_exterior hb)) hx

end LeanLibrary.FullPlaneDomains

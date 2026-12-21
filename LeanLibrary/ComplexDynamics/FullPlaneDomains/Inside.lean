module

public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Defs

public section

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

theorem interior_full {L : Set ℂ}
    (hc : IsConnected (filledHull L)ᶜ)
    (hu : ¬ Bornology.IsBounded (interior (filledHull L))ᶜ) :
    filledHull (interior (filledHull L)) ⊆ interior (filledHull L) := by
  -- BEGIN PROOF
  have hp : IsPreconnected (interior (filledHull L))ᶜ := by
    rw [← closure_compl]
    exact hc.isPreconnected.closure
  exact (TauCeti.filledHull_eq_self hp hu).le
  -- END PROOF

end LeanLibrary.FullPlaneDomains

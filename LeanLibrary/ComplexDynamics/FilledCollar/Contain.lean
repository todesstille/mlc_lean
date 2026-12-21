module

public import LeanLibrary.ComplexDynamics.FilledCollar.Defs

public section

namespace LeanLibrary.FilledCollar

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

theorem hull_containment {D L : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hf : frontier D ⊆ interior L) : closure D ⊆ interior (filledHull L) := by
  -- BEGIN PROOF
  have hD : D ⊆ filledHull L :=
    subset_filledHull_of_frontier_subset hb (hf.trans interior_subset)
  rw [closure_eq_interior_union_frontier, ho.interior_eq]
  exact union_subset (interior_maximal hD ho)
    (hf.trans (interior_mono subset_filledHull))
  -- END PROOF

end LeanLibrary.FilledCollar

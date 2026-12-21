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

theorem hull_shell {L : Set ℂ} (hl : IsClosed L) :
    filledHull L \ interior (filledHull L) ⊆ L := by
  -- BEGIN PROOF
  have hi : filledHull L \ L ⊆ interior (filledHull L) :=
    hl.isOpen_filledHull_sdiff.subset_interior_iff.mpr sdiff_subset
  intro z hz
  by_contra hn
  exact hz.2 (hi ⟨hz.1, hn⟩)
  -- END PROOF

end LeanLibrary.FilledCollar

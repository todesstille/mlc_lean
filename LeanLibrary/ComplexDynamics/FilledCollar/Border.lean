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

theorem strict_shell {f : ℂ → ℂ} {N L : Set ℂ}
    (hs : StrictPull f N L)
    (hm : MapsTo f (frontier (N ∩ f ⁻¹' interior (filledHull L))) (filledHull L \ interior (filledHull L)))
    (hi : filledHull L \ interior (filledHull L) ⊆ L) :
    frontier (N ∩ f ⁻¹' interior (filledHull L)) ⊆ interior L := by
  -- BEGIN PROOF
  intro z hz
  exact hs z (closure_mono inter_subset_left (frontier_subset_closure hz)) (hi (hm hz))
  -- END PROOF

end LeanLibrary.FilledCollar

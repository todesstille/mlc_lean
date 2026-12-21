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

theorem component_full {D : Set ℂ} {x : ℂ} (ho : IsOpen D) (hf : filledHull D ⊆ D)
    (he : ∀ y ∈ D, ∃ z ∈ closure (connectedComponentIn D y), z ∉ D)
    (ha : ∀ y ∉ connectedComponentIn D x,
      closure (connectedComponentIn D y) ⊆ (connectedComponentIn D x)ᶜ) :
    filledHull (connectedComponentIn D x) ⊆ connectedComponentIn D x := by
  -- BEGIN PROOF
  have hs := filledHull_mono (connectedComponentIn_subset D x)
  intro y hy
  have hyD := hf (hs hy)
  by_contra hyn
  obtain ⟨z, hz, hzD⟩ := he y hyD
  have hc : IsPreconnected (closure (connectedComponentIn D y)) :=
    isPreconnected_connectedComponentIn.closure
  have hyC := subset_closure (mem_connectedComponentIn hyD)
  have hzC := hc.subset_connectedComponentIn hyC (ha y hyn) hz
  exact hzD (hf (hs ((mem_filledHull_iff_of_mem_connectedComponentIn hzC).mpr hy)))
  -- END PROOF

end LeanLibrary.FullPlaneDomains

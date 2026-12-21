module

public import LeanLibrary.ComplexDynamics.FullPreimages.Defs

public section

namespace LeanLibrary.FullPreimages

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
open LeanLibrary.FullPlaneDomains
open LeanLibrary.FullTrappedSet LeanLibrary.ProperComponent

theorem hole_buffer {D : Set ℂ} {z : ℂ} (ho : IsOpen D) (hz : z ∉ D)
    (hh : z ∈ filledHull D) :
    ∃ B : Set ℂ, IsOpen B ∧ z ∈ B ∧ IsCompact (closure B) ∧ frontier B ⊆ D := by
  -- BEGIN PROOF
  have hc : IsClosed Dᶜ := ho.isClosed_compl
  have hk : IsCompact (connectedComponentIn Dᶜ z) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc.connectedComponentIn, mem_filledHull_iff.mp hh⟩
  obtain ⟨B, hB, hzB, hK, hf⟩ := hc.exists_isOpen_isCompact_closure_disjoint_frontier hk
  refine ⟨B, hB, hzB (mem_connectedComponentIn hz), hK, ?_⟩
  intro w hw
  by_contra hn
  exact Set.disjoint_left.mp hf hw hn
  -- END PROOF

end LeanLibrary.FullPreimages

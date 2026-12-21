module

public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Defs

public section

namespace LeanLibrary.SheetNeighborhood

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

theorem sheet_frontier_free {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ} {N : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N)
    (hi : ∀ z ∈ closure N, potential c z ≤ 1 →
      (quadraticMap c)^[m+1] z ∈ closure (characteristicSector g x a b) → z ∈ closure U) :
    Disjoint (((quadraticMap c)^[m+1]) '' frontier N) (sectorBase c x g a b) := by
  -- BEGIN PROOF
  refine Set.disjoint_left.mpr ?_
  rintro w ⟨z, hz, rfl⟩ hw
  have hf : z ∈ filled c := (filled_iter_iff c z (m + 1)).mp hw.2
  have hp : potential c z = 0 := potential_zero.mpr hf
  have hU := hi z (frontier_subset_closure hz) (by rw [hp]; norm_num) hw.1
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr k.opened) hz (k.base ⟨hU, hf⟩)
  -- END PROOF

end LeanLibrary.SheetNeighborhood

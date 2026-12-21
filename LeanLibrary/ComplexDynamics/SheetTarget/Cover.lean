module

public import LeanLibrary.ComplexDynamics.SheetTarget.Defs

public section

namespace LeanLibrary.SheetTarget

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

theorem cover_roots {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U N : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N) :
    (quadraticMap c) ⁻¹' sectorBase c x g a b ⊆ ((quadraticMap c)^[m]) '' N := by
  -- BEGIN PROOF
  intro z hz
  have hz' : quadraticMap c z ∈ closure (characteristicSector g x a b) := hz.1
  obtain ⟨w, hw, he⟩ := (closed_branch_bijective h).surjOn hz'
  have hf : (quadraticMap c)^[m + 1] w ∈ filled c := by
    rw [iterate_succ_apply', he]
    exact hz.2
  exact ⟨w, k.base ⟨hw, (filled_iter_iff c w (m + 1)).mp hf⟩, he⟩
  -- END PROOF

end LeanLibrary.SheetTarget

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

theorem target_base {c : ℂ} {m : ℕ} {N A : Set ℂ}
    (hi : Disjoint (((quadraticMap c)^[m+1]) '' frontier N) A)
    (hc : (quadraticMap c) ⁻¹' A ⊆ ((quadraticMap c)^[m]) '' N) :
    A ⊆ sheetTarget c m N := by
  -- BEGIN PROOF
  intro z hz
  refine ⟨fun hf => Set.disjoint_left.mp hi hf hz, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact hw (hc (show w ∈ quadraticMap c ⁻¹' A from hz))
  -- END PROOF

end LeanLibrary.SheetTarget

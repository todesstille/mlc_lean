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

theorem closed_sheet_inclusion {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ} {N : Set ℂ} {z : ℂ}
    (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N)
    (hz : z ∈ closure N) (ht : potential c z ≤ 1)
    (hs : (quadraticMap c)^[m+1] z ∈ closure (characteristicSector g x a b)) :
    z ∈ closure U ∧ z ∈ closure (characteristicSector g x a b) := by
  -- BEGIN PROOF
  obtain ⟨E, hE, hNE⟩ := k.extension
  have hu := low_sheet_test h hE (hNE hz) ht hs
  exact ⟨hu, closure_mono h.result.subset hu⟩
  -- END PROOF

end LeanLibrary.SheetNeighborhood

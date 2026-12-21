module

public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Defs

public section

namespace LeanLibrary.PhaseCoincidence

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
open LeanLibrary.FullPreimages
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnConnectivity LeanLibrary.FullPlaneDomains
open LeanLibrary.BufferedReturn
open LeanLibrary.ReturnFilledSet
open LeanLibrary.PolynomialLikeReturn
open LeanLibrary.ConformalTarget
open LeanLibrary.CriticalPhase
open LeanLibrary.ClosedPullback
open LeanLibrary.CriticalRenormalization
open LeanLibrary.CharacteristicBoundary LeanLibrary.ReturnPieces LeanLibrary.AngularWindows LeanLibrary.WindowSide LeanLibrary.WindowPullback
open LeanLibrary.IntermediateImages

theorem common_return {c x : ℂ} {X : Set ℂ} {n i j : ℕ} {z : ℂ} (h : PhaseCycle c X n x)
    (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hz : (quadraticMap c)^[n-i] z ∈ phase c X (if j < i then n-i+j else j-i))
    (hw : z ∈ phase c X i) : (quadraticMap c)^[n-i] z = x := by
  -- BEGIN PROOF
  let k := if j < i then n - i + j else j - i
  have hk : 0 < k ∧ k < n := by
    dsimp [k]
    split <;> omega
  have hX : (quadraticMap c)^[n-i] z ∈ X := by
    obtain ⟨y, hy, rfl⟩ := hw
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, ← h.onto]
    exact ⟨y, hy, rfl⟩
  exact mem_singleton_iff.mp (h.initial k hk.1 hk.2 ⟨hX, hz⟩)
  -- END PROOF

end LeanLibrary.PhaseCoincidence

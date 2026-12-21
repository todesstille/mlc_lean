module

public import LeanLibrary.ComplexDynamics.SimplePhases.Defs

public section

namespace LeanLibrary.SimplePhases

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
open LeanLibrary.PhaseCoincidence

theorem same_phase_vertex {c x : ℂ} {X : Set ℂ} {n i j : ℕ} (h : PhaseCycle c X n x)
    (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (he : (quadraticMap c)^[i] x = (quadraticMap c)^[j] x) :
    phase c X i \ phase c X j = phase c (X \ {x}) i := by
  -- BEGIN PROOF
  apply Subset.antisymm
  · rintro w ⟨⟨z, hz, rfl⟩, hw⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    intro hzx
    have hz' : z = x := mem_singleton_iff.mp hzx
    subst z
    exact hw ⟨x, h.vertex, he.symm⟩
  · rintro w ⟨z, ⟨hz, hzx⟩, rfl⟩
    have ha : (quadraticMap c)^[i] z ∈ phase c X i := ⟨z, hz, rfl⟩
    refine ⟨ha, fun hb => ?_⟩
    have hzi := (phase_coincidence h hi hj hne ha hb).1
    exact hzx (mem_singleton_iff.mpr (h.simple i hi hz h.vertex hzi))
  -- END PROOF

end LeanLibrary.SimplePhases

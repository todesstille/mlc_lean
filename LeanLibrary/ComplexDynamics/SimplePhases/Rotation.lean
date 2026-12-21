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

theorem simple_rotate {c : ℂ} {X : Set ℂ} {m : ℕ} (he : ((quadraticMap c)^[m+1]) '' X = X)
    (hs : SimplePhases c X (m+1)) : SimplePhases c (phase c X m) (m+1) := by
  -- BEGIN PROOF
  have hzero : phase c (phase c X m) 0 = phase c X m := by
    rw [phase, iterate_zero, image_id]
  intro i j hi hj hne
  cases i with
  | zero =>
    cases j with
    | zero => exact (hne rfl).elim
    | succ j =>
      rw [hzero, rotated_phase he j]
      exact hs m j (Nat.lt_succ_self m) (by omega) (by omega)
  | succ i =>
    cases j with
    | zero =>
      rw [rotated_phase he i, hzero]
      exact hs i m (by omega) (Nat.lt_succ_self m) (by omega)
    | succ j =>
      rw [rotated_phase he i, rotated_phase he j]
      exact hs i j (by omega) (by omega) (by omega)
  -- END PROOF

end LeanLibrary.SimplePhases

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

theorem simple_restriction {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U)
    (hs : SimplePhases c (phase c (trapped c (m+1) U) m) (m+1)) :
    SimplyRenormalizable (m+1) c := by
  -- BEGIN PROOF
  obtain ⟨D, V, hq, h0, he⟩ := critical_restriction h hr hc
  exact ⟨Nat.succ_pos m, D, V, hq, h0, he.symm ▸ hs⟩
  -- END PROOF

end LeanLibrary.SimplePhases

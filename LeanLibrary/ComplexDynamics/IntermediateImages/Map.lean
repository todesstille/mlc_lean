module

public import LeanLibrary.ComplexDynamics.IntermediateImages.Defs

public section

namespace LeanLibrary.IntermediateImages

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

theorem phase_remainder {c : ℂ} {U S : Set ℂ} {n i : ℕ} (h : MapsTo ((quadraticMap c)^[n]) U S)
    (hi : i ≤ n) : MapsTo ((quadraticMap c)^[n-i]) (phase c U i) S := by
  -- BEGIN PROOF
  rintro w ⟨z, hz, rfl⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]
  exact h hz
  -- END PROOF

end LeanLibrary.IntermediateImages

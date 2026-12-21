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

theorem propagate_left {g : ℂ → ℂ} {c : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ} (ha : a < b)
    (hs : angularWindow g (angleAfter 0 a) (angleAfter 0 a+windowScale a b m 0) ⊆ U)
    (hw : ∀ (t w : ℝ) (D : Set ℂ), angularWindow g t (t+w) ⊆ D →
      angularWindow g (2*t) (2*t+2*w) ⊆ quadraticMap c '' D) (i : ℕ) :
    angularWindow g (angleAfter i a) (angleAfter i a+windowScale a b m i) ⊆ phase c U i := by
  -- BEGIN PROOF
  induction i with
  | zero => simpa only [phase, Function.iterate_zero, image_id] using hs
  | succ i ih =>
      rw [angle_next i a, (stage_scale ha m i).2]
      simpa only [phase, Function.iterate_succ', image_comp] using
        (hw (angleAfter i a) (windowScale a b m i) (phase c U i) ih)
  -- END PROOF

end LeanLibrary.IntermediateImages

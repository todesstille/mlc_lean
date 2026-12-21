module

public import LeanLibrary.ComplexDynamics.ConformalTarget.Defs

public section

namespace LeanLibrary.ConformalTarget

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

theorem post_proper {f j : ℂ → ℂ} {c : ℂ} {D V W : Set ℂ}
    (h : DegreeTwoOn f D V c) (k : ConformalOn j V W)
    (K : Set ℂ) (hs : K ⊆ W) (hk : IsCompact K) : IsCompact (pullDomain (j ∘ f) D K) := by
  -- BEGIN PROOF
  have hp : pullDomain (j ∘ f) D K = pullDomain f D (pullDomain j V K) := by
    ext z
    change (z ∈ D ∧ j (f z) ∈ K) ↔ z ∈ D ∧ f z ∈ V ∧ j (f z) ∈ K
    exact ⟨fun ⟨hz, hzK⟩ => ⟨hz, h.maps hz, hzK⟩, fun ⟨hz, _, hzK⟩ => ⟨hz, hzK⟩⟩
  rw [hp]
  exact h.proper _ inter_subset_left (compact_lift k hk hs)
  -- END PROOF

end LeanLibrary.ConformalTarget

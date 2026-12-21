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

theorem post_regular {f j : ℂ → ℂ} {c : ℂ} {D V W : Set ℂ}
    (h : DegreeTwoOn f D V c) (k : ConformalOn j V W)
    (w : ℂ) (hw : w ∈ W) (hne : w ≠ j c) :
    ∃ a b, a ≠ b ∧ ∀ z, z ∈ D ∧ (j ∘ f) z = w ↔ z = a ∨ z = b := by
  -- BEGIN PROOF
  obtain ⟨v, hv, hjv⟩ := k.bijective.surjOn hw
  have hn : v ≠ c := fun he => hne (hjv.symm.trans (congrArg j he))
  obtain ⟨a, b, hab, hs⟩ := h.regular v hv hn
  refine ⟨a, b, hab, fun z => ?_⟩
  constructor
  · rintro ⟨hz, hjz⟩
    exact (hs z).mp ⟨hz, k.bijective.injOn (h.maps hz) hv (hjz.trans hjv.symm)⟩
  · intro hz
    obtain ⟨hD, hf⟩ := (hs z).mpr hz
    exact ⟨hD, (congrArg j hf).trans hjv⟩
  -- END PROOF

end LeanLibrary.ConformalTarget

module

public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Defs

public section

namespace LeanLibrary.PolynomialLikeReturn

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

theorem ordinary_pair {f : ℂ → ℂ} {D V : Set ℂ} {c : ℂ} {w : ℂ}
    (h : DegreeTwoOn f D V c) (hw : w ∈ V) (hn : w ≠ c) :
    (D ∩ f ⁻¹' {w}).ncard = 2 := by
  -- BEGIN PROOF
  obtain ⟨a, b, hab, he⟩ := h.regular w hw hn
  have hs : D ∩ f ⁻¹' {w} = {a, b} := by
    ext z
    simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff] using he z
  rw [hs, Set.ncard_pair hab]
  -- END PROOF

end LeanLibrary.PolynomialLikeReturn

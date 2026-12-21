module

public import LeanLibrary.ComplexDynamics.BufferedReturn.Defs

public section

namespace LeanLibrary.BufferedReturn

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

theorem strict_component {c : ℂ} {f : ℂ → ℂ} {N W V : Set ℂ}
    (hs : closure (N ∩ f ⁻¹' W) ⊆ W)
    (he : V = connectedComponentIn W c) (hi : V ⊆ W)
    (hc : c ∈ N ∩ f ⁻¹' V) (hk : IsConnected (N ∩ f ⁻¹' V)) :
    closure (N ∩ f ⁻¹' V) ⊆ V := by
  -- BEGIN PROOF
  have hsub : N ∩ f ⁻¹' V ⊆ N ∩ f ⁻¹' W :=
    inter_subset_inter Subset.rfl (preimage_mono hi)
  have hcl : closure (N ∩ f ⁻¹' V) ⊆ W := (closure_mono hsub).trans hs
  simpa only [← he] using
    hk.isPreconnected.closure.subset_connectedComponentIn (subset_closure hc) hcl
  -- END PROOF

end LeanLibrary.BufferedReturn

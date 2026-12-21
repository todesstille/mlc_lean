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

theorem select_component {K L : Set ℂ} {c : ℂ} (hl : IsCompact L) (hk : IsConnected K) (hc : c ∈ K)
    (hi : K ⊆ interior L) :
    ∃ V, FullDomain V ∧ c ∈ V ∧ K ⊆ V ∧ V ⊆ interior (filledHull L) ∧
      V = connectedComponentIn (interior (filledHull L)) c := by
  -- BEGIN PROOF
  have hK : K ⊆ interior (filledHull L) := hi.trans (interior_mono subset_filledHull)
  have hc' := hK hc
  exact ⟨connectedComponentIn (interior (filledHull L)) c, hull_domain hl hc',
    mem_connectedComponentIn hc', hk.isPreconnected.subset_connectedComponentIn hc hK,
    connectedComponentIn_subset _ _, rfl⟩
  -- END PROOF

end LeanLibrary.BufferedReturn

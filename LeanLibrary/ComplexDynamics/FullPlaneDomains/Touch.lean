module

public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Defs

public section

namespace LeanLibrary.FullPlaneDomains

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

theorem component_hits_exterior {D : Set ℂ} {x : ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hx : x ∈ D) :
    ∃ z ∈ closure (connectedComponentIn D x), z ∉ D := by
  -- BEGIN PROOF
  have hf : frontier (connectedComponentIn D x) ⊆ Dᶜ := by
    simpa only [compl_compl] using
      (LeanLibrary.ParameterRayCuts.cut_edge (x := x) ho.isClosed_compl)
  have hn : (frontier (connectedComponentIn D x)).Nonempty := by
    by_contra he
    have hc := isClopen_iff_frontier_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp he)
    have hu := hc.eq_univ ⟨x, mem_connectedComponentIn hx⟩
    have hb' : Bornology.IsBounded (connectedComponentIn D x) :=
      hb.subset (connectedComponentIn_subset D x)
    exact NormedSpace.unbounded_univ ℝ ℂ (hu ▸ hb')
  obtain ⟨z, hz⟩ := hn
  exact ⟨z, frontier_subset_closure hz, hf hz⟩
  -- END PROOF

end LeanLibrary.FullPlaneDomains

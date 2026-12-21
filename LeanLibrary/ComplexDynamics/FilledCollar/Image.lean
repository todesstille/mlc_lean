module

public import LeanLibrary.ComplexDynamics.FilledCollar.Defs

public section

namespace LeanLibrary.FilledCollar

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

theorem lift_shell {f : ℂ → ℂ} {N H : Set ℂ}
    (ho : IsOpen N) (hc : Continuous f) (hh : IsClosed H)
    (hd : Disjoint (f '' frontier N) H) :
    MapsTo f (frontier (N ∩ f ⁻¹' interior H)) (H \ interior H) := by
  -- BEGIN PROOF
  intro z hz
  have hcN : z ∈ closure N :=
    closure_mono inter_subset_left (frontier_subset_closure hz)
  have hcH : z ∈ closure (f ⁻¹' H) :=
    closure_mono (inter_subset_right.trans (preimage_mono interior_subset))
      (frontier_subset_closure hz)
  have hf : f z ∈ H := by
    rwa [(hh.preimage hc).closure_eq] at hcH
  have hN : z ∈ N := by
    by_contra hn
    have hz' : z ∈ frontier N := ⟨hcN, fun hi => hn (interior_subset hi)⟩
    exact Set.disjoint_left.mp hd ⟨z, hz', rfl⟩ hf
  refine ⟨hf, fun hi => hz.2 ?_⟩
  have hop : IsOpen (N ∩ f ⁻¹' interior H) := ho.inter (isOpen_interior.preimage hc)
  rw [hop.interior_eq]
  exact ⟨hN, hi⟩
  -- END PROOF

end LeanLibrary.FilledCollar

module

public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Defs

public section

namespace LeanLibrary.SheetNeighborhood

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

theorem bounded_buffer {B D : Set ℂ} (hk : IsCompact B) (ho : IsOpen D) (hi : B ⊆ D) :
    ∃ N : Set ℂ, IsOpen N ∧ Bornology.IsBounded N ∧ B ⊆ N ∧ closure N ⊆ D := by
  -- BEGIN PROOF
  obtain ⟨U, hU, hBU, hUD⟩ := normal_exists_closure_subset hk.isClosed ho hi
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hk.isBounded
  refine ⟨U ∩ ball 0 r, hU.inter isOpen_ball, isBounded_ball.subset inter_subset_right,
    fun z hz => ⟨hBU hz, hr hz⟩, ?_⟩
  exact (closure_mono inter_subset_left).trans hUD
  -- END PROOF

end LeanLibrary.SheetNeighborhood

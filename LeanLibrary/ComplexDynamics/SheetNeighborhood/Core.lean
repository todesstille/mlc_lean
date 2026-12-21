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

theorem sheet_part {c : ℂ} (U : Set ℂ) :
    IsCompact (closure U ∩ filled c) ∧ closure U ∩ filled c ⊆ lowSheet c U := by
  -- BEGIN PROOF
  refine ⟨(filled_compact c).of_isClosed_subset
    (isClosed_closure.inter (filled_compact c).isClosed) inter_subset_right, ?_⟩
  intro z hz
  exact ⟨hz.1, (potential_zero.mpr hz.2).trans_le zero_le_one⟩
  -- END PROOF

end LeanLibrary.SheetNeighborhood

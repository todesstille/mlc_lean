module

public import LeanLibrary.ComplexDynamics.SectorCollars.Defs

public section

namespace LeanLibrary.SectorCollars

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

theorem collar_compact {g : ℂ → ℂ} {c : ℂ} (h : ExteriorChart c g) (x : ℂ) (S : Set ℂ)
    (δ : ℝ) {η : ℝ} (he : η ≤ 1) : IsCompact (collar c x S δ η) := by
  -- BEGIN PROOF
  have hs : IsClosed (closure S ∪ closedBall x δ) := isClosed_closure.union isClosed_closedBall
  have hc : IsClosed {z | potential c z ≤ η} := isClosed_le (continuous_potential c) continuous_const
  have hk : IsClosed (collar c x S δ η) := hs.inter hc
  exact (compact_low h hs).of_isClosed_subset hk (fun _ hz => ⟨hz.1, hz.2.trans he⟩)
  -- END PROOF

end LeanLibrary.SectorCollars

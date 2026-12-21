module

public import LeanLibrary.ComplexDynamics.SafeCaps.Defs

public section

namespace LeanLibrary.SafeCaps

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorApproaches
open LeanLibrary.DenseLanding

theorem cap_closure {T : Set (ℂ × ℝ)} (ht : T.Finite) {z : ℂ} (hz : z ∈ closure (capUnion T)) :
    ∃ p ∈ T, z ∈ closedBall p.1 p.2 := by
  -- BEGIN PROOF
  have hc : IsClosed (⋃ p ∈ T, closedBall p.1 p.2) :=
    ht.isClosed_biUnion fun _ _ => isClosed_closedBall
  have hi : capUnion T ⊆ ⋃ p ∈ T, closedBall p.1 p.2 :=
    iUnion_mono fun _ => iUnion_mono fun _ => ball_subset_closedBall
  obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp (closure_minimal hi hc hz)
  exact ⟨p, hp, hzp⟩
  -- END PROOF

end LeanLibrary.SafeCaps

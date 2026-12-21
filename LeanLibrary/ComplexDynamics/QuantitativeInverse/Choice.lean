module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem chosen_inverse {v : ℂ → ℂ} {r : ℝ} (hi : InjOn v (closedBall (0 : ℂ) r))
    (hc : ball (v 0) (r/2) ⊆ v '' ball (0 : ℂ) r) :
    LeftInvOn (localInv v r) v (ball 0 r) ∧
    RightInvOn (localInv v r) v (ball (v 0) (r/2)) ∧
    MapsTo (localInv v r) (ball (v 0) (r/2)) (ball 0 r) := by
  -- BEGIN PROOF
  have hl : LeftInvOn (localInv v r) v (ball 0 r) :=
    (hi.mono ball_subset_closedBall).leftInvOn_invFunOn
  refine ⟨hl, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hc hw
    change v (localInv v r (v z)) = v z
    rw [hl hz]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hc hw
    change localInv v r (v z) ∈ ball 0 r
    rw [hl hz]
    exact hz
  -- END PROOF

end LeanLibrary.QuantitativeInverse

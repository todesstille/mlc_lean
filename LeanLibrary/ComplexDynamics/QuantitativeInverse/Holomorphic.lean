module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem analytic_inverse {v g : ℂ → ℂ} {r : ℝ} (h : Controlled v r)
    (hn : ∀ z ∈ closedBall (0 : ℂ) r, deriv v z ≠ 0)
    (hl : LeftInvOn g v (ball 0 r)) (hc : ball (v 0) (r/2) ⊆ v '' ball (0 : ℂ) r) :
    AnalyticOnNhd ℂ g (ball (v 0) (r/2)) := by
  -- BEGIN PROOF
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hc hw
  have hz' := ball_subset_closedBall hz
  have hnear : ∀ᶠ u in 𝓝 z, u ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds hz
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 z] g ∘ v :=
    hnear.mono fun _ hz₁ => (hl hz₁).symm
  exact (analyticAt_comp_iff_of_deriv_ne_zero (h.analytic z hz') (hn z hz')).mp
    (analyticAt_id.congr he)
  -- END PROOF

end LeanLibrary.QuantitativeInverse

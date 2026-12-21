module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem branch_outside {p : ℕ} {c z l : ℂ} {F : ℂ → ℂ} (hp : 0 < p) (hl : ‖l‖ = 1)
    (h : Branch p c z l F)
    (hu : ∀ f : ℂ → ℂ, ContinuousAt f l → (∀ᶠ u in 𝓝 l, u ∈ disk → f u = u) → f l = l) :
    c ∉ locus p := by
  -- BEGIN PROOF
  intro hc
  have hcont : ContinuousAt (mu p) (F l) := by
    rw [h.base]
    exact (multiplier_regular hc).1.continuousAt
  have he : mu p (F l) = l := hu (mu p ∘ F) (hcont.comp h.analytic.continuousAt)
    ((branch_inside hp h).mono fun u hu' hud => (hu' hud).2)
  rw [h.base] at he
  have hnorm : ‖mu p c‖ < 1 := mem_ball_zero_iff.mp (mu_mem p hc)
  rw [he, hl] at hnorm
  exact (lt_irrefl _) hnorm
  -- END PROOF

end LeanLibrary.ClosedComponents

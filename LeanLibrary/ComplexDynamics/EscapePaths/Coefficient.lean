module

public import LeanLibrary.ComplexDynamics.EscapePaths.Sum

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {m : ℕ} {v c : ℂ} {r M : ℝ} {f g : ℂ → ℂ}

/-- The coefficient of degree m, all earlier terms being zero. -/
def Coeff (v : ℂ) (m : ℕ) (f : ℂ → ℂ) (c : ℂ) : Prop :=
  Tendsto (fun u => f u / (u-v)^m) (𝓝[≠] v) (𝓝 c)

theorem leading (hf : AnalyticAt ℂ f v) (hn : ¬ ∀ᶠ u in 𝓝 v, f u = 0) :
    ∃ m c, c ≠ 0 ∧ Coeff v m f c := by
  obtain ⟨m,g,hg,hc,he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨m,_,hc,(hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu h
  have hne : (u-v)^m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr h)
  rw [hu,smul_eq_mul,mul_div_cancel_left₀ _ hne]

/-- Schwarz estimate on half the common radius. -/
theorem Coeff.bound (h : Coeff v m f c) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball v r)) (hb : ∀ u ∈ ball v r, ‖f u‖ ≤ M) :
    ‖c‖ ≤ M / (r/2)^m := by
  classical
  let G := update (fun u => f u / (u-v)^m) v c
  have hG : DifferentiableOn ℂ G (ball v r) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds v hr)).mp ⟨?_,continuousAt_update_same.mpr h⟩
    intro u hu
    have hn : u ≠ v := hu.2
    have hd := (hf _ hu.1).differentiableAt.div
      (((show DifferentiableAt ℂ (fun z : ℂ => z) u from differentiableAt_id).sub_const v).pow m)
      (pow_ne_zero _ (sub_ne_zero.mpr hn))
    apply DifferentiableAt.differentiableWithinAt
    apply hd.congr_of_eventuallyEq
    exact (eventually_ne_nhds hn).mono fun _ hz => update_of_ne hz _ _
  have hs : closure (ball v (r/2)) ⊆ ball v r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hz : v ∈ closure (ball v (r/2)) := subset_closure (mem_ball_self (half_pos hr))
  have hh : ‖G v‖ ≤ M / (r/2)^m := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball)
      (hG.mono hs).diffContOnCl _ hz
    intro u hu
    have he : ‖u-v‖ = r/2 := by
      rw [← dist_eq_norm]
      exact frontier_ball_subset_sphere hu
    have hn : u ≠ v := sub_ne_zero.mp (norm_pos_iff.mp (he.symm ▸ half_pos hr))
    unfold G
    rw [update_of_ne hn,norm_div,norm_pow,he]
    exact div_le_div_of_nonneg_right (hb _ (hs (frontier_subset_closure hu))) (by positivity)
  simpa [G] using hh

end LeanLibrary.EscapePaths

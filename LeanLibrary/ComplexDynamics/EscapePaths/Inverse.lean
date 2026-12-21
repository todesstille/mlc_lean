module

public import LeanLibrary.ComplexDynamics.EscapePaths.Strip

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

structure Inverse (F : ℂ → ℂ) (D : Set ℂ) (g : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ g (high 0)
  inside : MapsTo g (high 0) D
  right : ∀ z ∈ high 0, F (g z) = target z

theorem regular_target (hu : u ∈ high 0) : target u ∈ regular_values := by
  refine ⟨Complex.exp_ne_zero _,fun he => ?_⟩
  have hh : 1 < ‖target u‖ := by
    rw [target_norm,Real.one_lt_exp_iff]
    have : 0 < u.im := hu
    positivity
  rw [he,norm_one] at hh
  exact lt_irrefl _ hh

theorem Sheet.inverse (s : Sheet F D) (hu : u ∈ high 0) (hv : v ∈ D)
    (he : F v = target u) : ∃ g, Inverse F D g ∧ g u = v := by
  obtain ⟨g,hg,h0,hd,hf⟩ := lift_convex (g := target) (high_open 0) (high_convex 0)
    s.cover s.cover_analytic (fun z _ => target_analytic z) (fun _ hz => regular_target hz) hu
    ((indicator_of_mem hv F).trans he)
  exact ⟨g,⟨hg,fun _ hz => s.on_cover (hd hz),fun z hz =>
    (indicator_of_mem (s.on_cover (hd hz)) F).symm.trans (hf z hz)⟩,h0⟩

theorem Sheet.endpoint_top {γ : ℝ → ℂ} (s : Sheet F D) (d : DisksAt F D 1)
    (hc : Continuous γ) (ha : ∀ t, Active F D k (γ t))
    (hl : Tendsto (mark F k ∘ γ) atTop (𝓝 p)) (hp : p ∉ D) :
    ∃ v ∈ Fiber F D p k, Tendsto γ atTop (𝓝 v) := by
  let j (t : ℝ) := -t⁻¹
  have h1 : Tendsto j (𝓝[<] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero
  have h2 : Tendsto j atTop (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [j] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg,?_⟩
    exact (eventually_gt_atTop 0).mono fun _ ht => neg_neg_of_pos (inv_pos.mpr ht)
  have h : Flight F D k (γ ∘ j) 0 p := by
    refine ⟨?_,hl.comp h1,hp⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ha _, hc.continuousAt.comp (continuousAt_id.inv₀
      (show t ≠ 0 from ne_of_lt ht)).neg⟩
  obtain ⟨w,hw,hh⟩ := h.endpoint s d
  exact ⟨w,hw,(hh.comp h2).congr' (Eventually.of_forall fun t => by simp [j])⟩

end LeanLibrary.EscapePaths

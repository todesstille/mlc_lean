module

public import LeanLibrary.ComplexDynamics.Tuning.SharpClip

/-! Backward orbits of a repelling germ and their exact exponential scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.RepellingDisk
variable {t w : ℂ}

/-- A repelling inverse orbit may be chosen inside any backwards-invariant
set accumulating at x. -/
theorem backward_orbit_in (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖)
    {W : Set ℂ}
    (hacc : ∃ᶠ z in 𝓝[≠] x, z ∈ W) (hinv : ∀ z, f z ∈ W → z ∈ W) :
    ∃ Z : ℕ → ℂ, Tendsto Z atTop (𝓝[≠] x) ∧ (∀ n, Z n ≠ x) ∧
      (∀ n, Z n ∈ W) ∧ ∀ n, f (Z (n+1)) = Z n := by
  obtain ⟨r,hr,_,L,hL,hg⟩ := repelling_disk hf hx ha
  have hp := zero_lt_one.trans hL
  have ht := hf.hasStrictDerivAt.map_nhds_eq (norm_pos_iff.mp (zero_lt_one.trans ha))
  rw [hx] at ht
  have hu : f '' ball x r ∈ 𝓝 x := ht ▸ image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨δ,hd,hi⟩ := Metric.mem_nhds_iff.mp hu
  let S := (ball x δ \ {x}) ∩ W
  have hh (z : S) : ∃ y : S, f y = z ∧ dist y.val x ≤ L⁻¹ * dist z.val x := by
    obtain ⟨y,hy,he⟩ := hi z.property.1.1
    have hg' := hg y hy
    rw [he] at hg'
    have h₁ := (le_inv_mul_iff₀ hp).mpr hg'
    have h₂ : dist y x < δ := h₁.trans_lt ((mul_le_of_le_one_left dist_nonneg
      (inv_le_one_of_one_le₀ hL.le)).trans_lt (mem_ball.mp z.property.1.1))
    exact ⟨⟨y,⟨mem_ball.mpr h₂,fun h => z.property.1.2 (he.symm.trans
      ((congrArg f (show y = x from h)).trans hx))⟩,hinv y (he.symm ▸ z.property.2)⟩,he,h₁⟩
  choose T hT using hh
  obtain ⟨w,hw,hb,hn⟩ := (hacc.and_eventually (show ∀ᶠ z in 𝓝[≠] x, z ∈ ball x δ ∧ z ≠ x
    from inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd)) self_mem_nhdsWithin)).exists
  let Z (n : ℕ) := T^[n] (⟨w,⟨hb,hn⟩,hw⟩ : S)
  have he (n : ℕ) : Z (n+1) = T (Z n) := iterate_succ_apply' _ _ _
  refine ⟨fun n => Z n,tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (Z n).property.1.2⟩,
    fun n => (Z n).property.1.2,fun n => (Z n).property.2,fun n => by simpa only [he] using (hT (Z n)).1⟩
  have hB (n : ℕ) : dist (Z n).val x ≤ L⁻¹ ^ n * δ := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using (mem_ball.mp (Z 0).property.1.1).le
    | succ n ih =>
      rw [he,pow_succ',mul_assoc]
      exact (hT (Z n)).2.trans (mul_le_mul_of_nonneg_left ih (by positivity))
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) hB (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hL)).mul_const δ)

theorem backward_orbit (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖) :
    ∃ Z : ℕ → ℂ, Tendsto Z atTop (𝓝[≠] x) ∧ (∀ n, Z n ≠ x) ∧
      ∀ n, f (Z (n+1)) = Z n := by
  obtain ⟨Z,hZ,hn,_,he⟩ := backward_orbit_in hf hx ha (W := Set.univ)
    (Eventually.frequently (.of_forall fun _ => mem_univ _)) (fun _ _ => mem_univ _)
  exact ⟨Z,hZ,hn,he⟩

theorem mean_decrement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {d : E} (h : Tendsto (fun n => u n - u (n+1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • u n) atTop (𝓝 (-d)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Finset.sum_range_sub',smul_sub,sub_sub_cancel,zero_smul,zero_sub] using
    (ht.smul (tendsto_const_nhds (x:=u 0))).sub h.cesaro_smul

variable {Z : ℕ → ℂ}

theorem backward_scale (hf : HasDerivAt f a x) (hx : f x = x) (ha : a ≠ 0)
    (ht : Tendsto Z atTop (𝓝[≠] x)) (hn : ∀ n, Z n ≠ x) (he : ∀ n, f (Z (n+1)) = Z n) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (-Real.log ‖Z n-x‖)) atTop (𝓝 (Real.log ‖a‖)) := by
  have hl : Tendsto (fun n => Real.log ‖Z n-x‖ - Real.log ‖Z (n+1)-x‖)
      atTop (𝓝 (Real.log ‖a‖)) := by
    refine ((hf.tendsto_slope.comp (ht.comp (tendsto_add_atTop_nat 1))).norm.log
      (norm_ne_zero_iff.mpr ha)).congr (fun n => ?_)
    simp only [comp_apply,slope_def_field,hx,he,norm_div]
    exact Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn _)))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn _)))
  simpa only [smul_eq_mul,← mul_neg,neg_neg] using
    (mean_decrement (u:=fun n => Real.log ‖Z n-x‖) hl).neg

end LeanLibrary.Tuning

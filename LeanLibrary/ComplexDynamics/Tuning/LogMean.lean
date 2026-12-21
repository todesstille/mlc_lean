module

public import LeanLibrary.ComplexDynamics.Tuning.InverseMean

/-! Asymptotic logarithmic increments at a fixed point. -/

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

/-- A conformal postcomposition changes the logarithm by a quantity
with a finite limit, for any two continuous choices of the lift. -/
theorem log_offset (hr : 0 < r) (hl : LogAt H l x r)
    (hu : ∀ᶠ z in 𝓝[≠] x, ContinuousAt u z ∧ Complex.exp (u z) = (G z-G x)/(z-x))
    (ha : a ≠ 0) (hd : HasDerivAt (H ∘ G.symm) a (G x)) :
    ∃ b : ℂ, Tendsto (fun z => l z - u z) (𝓝[≠] x) (𝓝 b) := by
  have ht : Tendsto G (𝓝[≠] x) (𝓝[≠] G x) :=
    tendsto_nhdsWithin_iff.mpr ⟨G.continuous.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hz => G.injective.ne hz⟩
  have hh : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x r \ {x} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have he : Tendsto (Complex.exp ∘ fun z => l z - u z) (𝓝[≠] x) (𝓝 a) := by
    refine (hd.tendsto_slope.comp ht).congr' ?_
    filter_upwards [hh,hu] with z hz hz'
    rw [comp_apply,comp_apply,Complex.exp_sub,hl.2 z hz,hz'.2,div_div_div_cancel_right₀
      (sub_ne_zero.mpr (show z ≠ x from hz.2)),slope_def_field]
    simp
  have hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt (fun z => l z - u z) z := by
    filter_upwards [hh,hu] with z hz hz' using
      (hl.1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)).sub hz'.1
  obtain ⟨b,_,h⟩ := log_limit_nonzero he hc ha
  exact ⟨b,h⟩

theorem log_increment (hr : 0 < r) (hl : LogAt H l x r)
    (ho : ∀ᶠ z in 𝓝[≠] x, ContinuousAt f z)
    (hf : HasDerivAt f a x) (hx : f x = x) (hn : a ≠ 0)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z)) (hb : b ≠ 0) :
    ∃ d : ℂ, Complex.exp d = b/a ∧ Tendsto (fun z => l (f z)-l z) (𝓝[≠] x) (𝓝 d) := by
  have ht := hf.tendsto_nhdsNE hn
  rw [hx] at ht
  have hh : Tendsto H (𝓝[≠] x) (𝓝[≠] H x) :=
    tendsto_nhdsWithin_iff.mpr ⟨H.continuous.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hz => H.injective.ne hz⟩
  have hs : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x r \ {x} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hL : ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z :=
    hs.mono fun _ hz => hl.1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  have hF : ∀ᶠ z in 𝓝[≠] x, ContinuousAt (fun w => l (f w)-l w) z := by
    filter_upwards [hL,ht.eventually hL,ho] with z hz hz' hf' using
      (hz'.comp hf').sub hz
  refine log_limit_nonzero ?_ hF (div_ne_zero hb hn)
  refine ((hg.tendsto_slope.comp hh).div hf.tendsto_slope hn).congr' ?_
  have hfix := he.self_of_nhds
  rw [hx] at hfix
  filter_upwards [hs,ht.eventually hs,mem_nhdsWithin_of_mem_nhds he] with z hz hz' hz''
  rw [Pi.div_apply,comp_apply,comp_apply,Complex.exp_sub,hl.2 _ hz',hl.2 _ hz,
    slope_def_field,slope_def_field,hx,← hz'',← hfix]
  exact div_div_div_comm _ _ _ _

variable {Z : ℕ → ℂ} {d : ℂ}

theorem mean_schwarz
    (hs : ∀ᶠ z in 𝓝[≠] x, ‖u z‖ ≤ s * ‖2*((-Real.log ‖z-x‖ : ℝ):ℂ)-u z‖)
    (ht : Tendsto Z atTop (𝓝[≠] x))
    (hu : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • u (Z n)) atTop (𝓝 (-d)))
    (hv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (-Real.log ‖Z n-x‖)) atTop (𝓝 R)) :
    ‖d‖ ≤ s * ‖2*(R:ℂ)+d‖ := by
  have hh := ((hv.ofReal.const_mul (2:ℂ)).sub hu).norm.const_mul s
  rw [sub_neg_eq_add] at hh
  rw [← norm_neg d]
  refine le_of_tendsto_of_tendsto hu.norm hh ?_
  filter_upwards [ht.eventually hs] with n hn
  simp only [ofReal_mul,ofReal_inv,ofReal_natCast,real_smul]
  rw [← mul_assoc,mul_comm (2:ℂ),mul_assoc,← mul_sub,norm_mul,norm_mul,
    mul_left_comm s]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

end LeanLibrary.Tuning

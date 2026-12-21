module

public import LeanLibrary.ComplexDynamics.Golusin.Geometry

/-! Sharp Fatou-coordinate estimates from the local Abel equation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

variable {S : Set ℂ} {e D : ℂ} {d : ℝ}

/-- The local relation is sufficient, including at a point of a domain
where the forward image is not globally contained in the domain. -/
theorem abel_identity (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z))
    (he : ∀ᶠ u in 𝓝 z, g (f u) = g u + 1) :
    f z ≠ z ∧ quotient g z (f z) * deriv f z = (deriv g z * (f z - z))^2 := by
  have hv := he.self_of_nhds
  have h : HasDerivAt (fun u => g u + 1) (deriv g (f z) * deriv f z) z :=
    (hg.differentiableAt.hasDerivAt.comp z hf.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (show (fun u => g u + 1) =ᶠ[𝓝 z] g ∘ f from Filter.EventuallyEq.symm he)
  have hd : deriv g z = deriv g (f z) * deriv f z := by simpa using h.deriv
  constructor
  · intro hn
    rw [hn] at hv
    simp at hv
  · rw [quotient, hv, add_sub_cancel_left, hd]
    ring

/-- The factor 1/2 is retained, and the ambiguity modulo πi is explicit. -/
def derivativeBound (g f : ℂ → ℂ) (z : ℂ) (B : ℝ) : Prop :=
  ∃ E : ℂ, exp (2 * E) * deriv f z = (deriv g z * (f z - z))^2 ∧ ‖E‖ ≤ B / 2

theorem abel_estimate (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z))
    (he : ∀ᶠ u in 𝓝 z, g (f u) = g u + 1)
    (h : f z ≠ z → ∃ L : ℂ, exp L = quotient g z (f z) ∧ ‖L‖ ≤ d) :
    derivativeBound g f z d := by
  obtain ⟨hn,hq⟩ := abel_identity hf hg he
  obtain ⟨L,hl,hb⟩ := h hn
  refine ⟨L/2, by rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0), hl, hq], ?_⟩
  rw [norm_div, norm_ofNat]
  gcongr

theorem fatou_half_plane (hg : AnalyticOnNhd ℂ g (half e d)) (hi : InjOn g (half e d))
    (hu : ‖e‖ = 1) (hz : z ∈ half e d) (hw : f z ∈ half e d)
    (hf : AnalyticAt ℂ f z) (he : ∀ᶠ u in 𝓝 z, g (f u) = g u + 1) :
    derivativeBound g f z (cost ((f z - z) / (step e d z + (f z - z))) 1) :=
  abel_estimate hf (hg _ hw) he (half_plane hg hi hu hz hw)

theorem fatou_disk (hg : AnalyticOnNhd ℂ g (ball c R)) (hi : InjOn g (ball c R))
    (hz : z ∈ ball c R) (hw : f z ∈ ball c R)
    (hf : AnalyticAt ℂ f z) (he : ∀ᶠ u in 𝓝 z, g (f u) = g u + 1) :
    derivativeBound g f z (cost ((f z - z) /
      (scale c R z - conj (z - c) / (R:ℂ) * (f z - z))) 1) :=
  abel_estimate hf (hg _ hw) he (disk hg hi hz hw)

/-- Correct for one prescribed continuous choice of log f'. -/
def adjusted (g f : ℂ → ℂ) (D : ℂ → ℂ) (z : ℂ) :=
  deriv g z * (f z - z) / exp (D z / 2)

theorem adjusted_sq {D : ℂ → ℂ} (h : derivativeBound g f z d)
    (hd : exp (D z) = deriv f z) :
    ∃ E : ℂ, exp E ^ 2 = adjusted g f D z ^ 2 ∧ ‖E‖ ≤ d / 2 := by
  obtain ⟨E,hE,hn⟩ := h
  refine ⟨E,?_,hn⟩
  have he (u : ℂ) : exp u ^ 2 = exp (2 * u) := by rw [two_mul, exp_add, sq]
  rw [adjusted, div_pow, eq_div_iff (pow_ne_zero 2 (exp_ne_zero _)), he, he,
    mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0), hd, hE]

/-- On any connected set with error strictly below π/2, just one sign
check fixes the square root throughout. No continuity of the witnesses E
is assumed. -/
theorem fix_sign {u : ℂ → ℂ} {B : ℂ → ℝ} (hs : IsPreconnected S)
    (hu : ContinuousOn u S) (hB : ∀ z ∈ S, B z < Real.pi / 2)
    (h : ∀ z ∈ S, ∃ E : ℂ, exp E ^ 2 = u z ^ 2 ∧ ‖E‖ ≤ B z)
    (hw : w ∈ S) (ha : 0 < (u w).re) :
    ∀ z ∈ S, ∃ E : ℂ, exp E = u z ∧ ‖E‖ ≤ B z := by
  have hp (z) (hz : z ∈ S) (E : ℂ) (he : ‖E‖ ≤ B z) : 0 < (exp E).re := by
    rw [exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      (abs_lt.mp ((abs_im_le_norm E).trans_lt (he.trans_lt (hB z hz)))))
  have hn (z) (hz : z ∈ S) : (u z).re ≠ 0 := by
    obtain ⟨E,he,hb⟩ := h z hz
    have hh := hp z hz E hb
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;>
      rw [he] at hh
    · exact hh.ne'
    · rw [neg_re] at hh
      linarith
  intro z hz
  obtain ⟨E,he,hb⟩ := h z hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact ⟨E,he,hb⟩
  · have hh := hp z hz E hb
    rw [he, neg_re] at hh
    obtain ⟨x,hx,h0⟩ := hs.intermediate_value hz hw (Complex.continuous_re.comp_continuousOn hu)
      (show (0:ℝ) ∈ Icc (u z).re (u w).re from ⟨by linarith, ha.le⟩)
    exact (hn x hx h0).elim

end LeanLibrary.Golusin

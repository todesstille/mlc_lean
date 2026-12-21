module

public import LeanLibrary.ComplexDynamics.ParabolicCorrespondence.Match

/-! ParabolicCorrespondence — Marked. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCorrespondence

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

/-- For either orientation, the physical parameter at a matched
return is localized at scale 1/(q³ n). The constant does not
depend on the return count or on the scale of the terminal ray. -/
theorem marked_match (hρ : 0 < ρ) (hr : ρ ≤ 1) (hB : 0 < B) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, 8*B+ρ⁻¹ < (n:ℝ) →
    ∀ (s u : ℂ) (b : ℝ), ‖s‖ = 1 → periodicDirection q u → 0 < b →
    ∀ (F G : ℂ → ℂ), AnalyticOnNhd ℂ (G-F) (wedge ρ) →
      (∀ a ∈ wedge ρ, ‖G a - F a‖ ≤ B) →
      (∀ a ∈ wedge ρ, F a + n = G a + a⁻¹ →
        terminal q n (plane q (s*a)) u b) →
      ∃ a ∈ wedge ρ, F a + n = G a + a⁻¹ ∧ ‖a - (n:ℂ)⁻¹‖ ≤ 2*B/(n:ℝ)^2 ∧
        parameterRay u (b/(2^q:ℝ)^n) = plane q (s*a) ∧
        (q:ℝ)^3 * dist (parameterRay u (b/(2^q:ℝ)^n)) (plane q 0) ≤ 84/(n:ℝ) := by
  filter_upwards [MeridianArc.scale 1] with q hs
  intro n hn s u b hv hu hb F G hf hd ht
  obtain ⟨a,⟨ha,he⟩,_⟩ := correspondence hρ hB hn hf hd
  have hh : (n:ℂ)-a⁻¹ = G a-F a := by linear_combination he
  have hl := location (a := a) hB (by linarith [inv_pos.mpr hρ] : 2*B < (n:ℝ))
    (by rw [hh];exact hd a ha) (nonzero ha)
  have he' : parameterRay u (b/(2^q:ℝ)^n) = plane q (s*a) := by
    refine terminal.ray (n := n) hu (by positivity) ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    exact ht a ha he
  refine ⟨a,ha,he,hl.2,he',?_⟩
  rw [he']
  have hv' : ‖s*a‖ = ‖a‖ := by rw [norm_mul,hv,one_mul]
  have hw := (hs (s*a) 0 (by rw [hv'];exact ha.1.le.trans hr) (by simp)).2
  rw [dist_zero_right,hv'] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hl.1 (by norm_num : (0:ℝ) ≤ 42)).trans_eq
    (by ring))

end LeanLibrary.ParabolicCorrespondence

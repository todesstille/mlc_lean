module

public import LeanLibrary.ComplexDynamics.ParabolicCorrespondence.Marked

/-! ParabolicCorrespondence — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCorrespondence

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

/-- The outstanding geometric input in the positive or negative chart.
The bounded holomorphic difference must be given on one fixed sector.
At a match one needs only the physical lift up to delays. -/
def targets (q m : ℕ) (u : ℂ) (h ρ B : ℝ) :=
  ∀ n > m, ∀ b ∈ Ico h (2^q*h), ∃ (s : ℂ) (F G : ℂ → ℂ),
    ‖s‖ = 1 ∧ AnalyticOnNhd ℂ (G-F) (wedge ρ) ∧ (∀ a ∈ wedge ρ, ‖G a - F a‖ ≤ B) ∧
    ∀ a ∈ wedge ρ, F a + n = G a + a⁻¹ → terminal q n (plane q (s*a)) u b

/-- Uniform in *all* heights below the cutoff, with an additional
inverse return-count gain. Both thresholds precede the choice of
the terminal height and targets. -/
theorem tails (hρ : 0 < ρ) (hr : ρ ≤ 1) (hB : 0 < B) :
    ∃ M : ℕ, ∀ᶠ q : ℕ in atTop, ∀ m ≥ M, ∀ u : ℂ, periodicDirection q u →
      ∀ h : ℝ, targets q m u h ρ B →
      ∀ r ∈ Ioo (0:ℝ) (h/(2^q:ℝ)^m),
        (q:ℝ)^3 * dist (parameterRay u r) (plane q 0) ≤ 84/((m:ℝ)+1) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (8*B+ρ⁻¹)
  refine ⟨M,?_⟩
  filter_upwards [marked_match hρ hr hB,eventually_gt_atTop 0] with q H hq
  intro m hm u hu h ht r hr'
  obtain ⟨n,hn,hv⟩ := scale_choice hq hr'.1 hr'.2
  obtain ⟨s,F,G,hs,hf,hb,hl⟩ := ht n hn _ hv
  have hn' := hM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast hm.trans hn.le)
  obtain ⟨a,ha,_,_,_,hw⟩ := H n hn' s u _ hs hu (mul_pos (by positivity) hr'.1)
    F G hf hb hl
  rw [mul_div_cancel_left₀ _ (by positivity)] at hw
  exact hw.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast hn))

end LeanLibrary.ParabolicCorrespondence

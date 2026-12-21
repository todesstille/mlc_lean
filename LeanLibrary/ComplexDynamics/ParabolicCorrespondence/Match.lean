module

public import LeanLibrary.ComplexDynamics.ParabolicCorrespondence.Clock

/-! ParabolicCorrespondence — Match. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCorrespondence

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

/-- Orbit correspondence in the local parameter a. Write F for the
incoming coordinate and G for the outgoing coordinate. Their difference
alone needs a bound. The threshold is uniform in both target functions. -/
theorem correspondence (hρ : 0 < ρ) (hB : 0 < B) (hn : 8*B+ρ⁻¹ < (n:ℝ))
    (hf : AnalyticOnNhd ℂ (G-F) (wedge ρ)) (hb : ∀ a ∈ wedge ρ, ‖G a - F a‖ ≤ B) :
    ∃! a, a ∈ wedge ρ ∧ F a + n = G a + a⁻¹ := by
  obtain ⟨a,⟨ha,he⟩,hu⟩ := match_clock hρ hB hn hf hb
  simp only [Pi.sub_apply] at he hu
  refine ⟨a,⟨ha,by linear_combination he⟩,?_⟩
  rintro z ⟨hz,hs⟩
  exact hu z ⟨hz,by linear_combination hs⟩

theorem uniform (hρ : 0 < ρ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ F G : ℂ → ℂ,
      AnalyticOnNhd ℂ F (wedge ρ) → AnalyticOnNhd ℂ G (wedge ρ) →
      (∀ a ∈ wedge ρ, ‖G a - F a‖ ≤ B) →
      ∃ a ∈ wedge ρ, F a + n = G a + a⁻¹ ∧
        ‖a‖ ≤ 2/(n:ℝ) ∧ ‖a - (n:ℂ)⁻¹‖ ≤ 2*B/(n:ℝ)^2 ∧
        ∀ v ∈ wedge ρ, F v + n = G v + v⁻¹ → v = a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (8*B+ρ⁻¹))] with n hn
  intro F G hf hg hb
  obtain ⟨a,⟨ha,he⟩,hu⟩ := correspondence hρ hB hn (hg.sub hf) hb
  have hh : (n:ℂ)-a⁻¹ = G a-F a := by linear_combination he
  have ht := location (a := a) hB (by linarith [inv_pos.mpr hρ] : 2*B < (n:ℝ))
    (by rw [hh];exact hb a ha) (nonzero ha)
  exact ⟨a,ha,he,ht.1,ht.2,fun v hv h => hu _ ⟨hv,h⟩⟩

/-- Uniform stability is measured in inverse time. -/
theorem stability (hρ : 0 < ρ) (hB : 0 < B) (hn : 8*B+ρ⁻¹ < (n:ℝ))
    (hf : AnalyticOnNhd ℂ F (wedge ρ)) (hb : ∀ a ∈ wedge ρ, ‖F a‖ ≤ B)
    (hv : v ∈ wedge ρ)
    (he : (n:ℂ)-v⁻¹ = F v) (hd : (n:ℂ)-w⁻¹ = G w) (hg : ‖G w‖ ≤ B) :
    dist v⁻¹ w⁻¹ ≤ 2 * dist (F w) (G w) := by
  have ha := contraction hρ hB hn hf hb
  have hl := ha.lipschitz (mem_closedBall_zero_iff.mpr (by linarith [hb v hv] : ‖F v‖ ≤ 2*B))
    (mem_closedBall_zero_iff.mpr (by linarith : ‖G w‖ ≤ 2*B))
  have hi : angle n (F v) = v := by simp [← he,angle]
  have hj : angle n (G w) = w := by simp [← hd,angle]
  rw [Function.comp_apply,Function.comp_apply,hi,hj] at hl
  have hh : dist v⁻¹ w⁻¹ = dist (F v) (G w) := by rw [← he,← hd,dist_sub_left]
  rw [hh]
  linarith [dist_triangle (F v) (F w) (G w)]

end LeanLibrary.ParabolicCorrespondence

module

public import LeanLibrary.ComplexDynamics.ParabolicCorrespondence.Sector

/-! ParabolicCorrespondence — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCorrespondence

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

/-- The signed clock is solved on the whole open sector, uniformly over
bounded holomorphic target functions. No limiting value of F at zero
is needed. The bound also excludes additional solutions off the disk. -/
theorem match_clock (hρ : 0 < ρ) (hB : 0 < B) (hn : 8*B+ρ⁻¹ < (n:ℝ))
    (hf : AnalyticOnNhd ℂ F (wedge ρ)) (hb : ∀ a ∈ wedge ρ, ‖F a‖ ≤ B) :
    ∃! a, a ∈ wedge ρ ∧ (n:ℂ)-a⁻¹ = F a := by
  obtain ⟨z,⟨hz,he⟩,hu⟩ := (contraction hρ hB hn hf hb).fixed
  have ha := (sector_disk hρ (by linarith : 2*(2*B)+ρ⁻¹ < (n:ℝ))
    (mem_closedBall_zero_iff.mp hz)).2
  have hi (w : ℂ) : (n:ℂ) - (angle n w)⁻¹ = w := by simp [angle]
  refine ⟨angle n z,⟨ha,(hi z).trans he.symm⟩,?_⟩
  rintro a ⟨ha',he'⟩
  have hs : angle n (F a) = a := by simp [angle,← he']
  have hh : F a = z := hu _ ⟨mem_closedBall_zero_iff.mpr (by linarith [hb a ha']),
    by rw [Function.comp_apply,hs]⟩
  rw [← hh,hs]

theorem location (hB : 0 < B) (hn : 2*B < (n:ℝ))
    (he : ‖(n:ℂ)-a⁻¹‖ ≤ B) (ha : a ≠ 0) :
    ‖a‖ ≤ 2/(n:ℝ) ∧ ‖a - (n:ℂ)⁻¹‖ ≤ 2*B/(n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast hn'.ne')
  have hp := norm_pos_iff.mpr ha
  have h := norm_sub_norm_le (n:ℂ) a⁻¹
  rw [norm_natCast,norm_inv] at h
  have hu : ‖a‖ ≤ 2/(n:ℝ) := by
    have hh : (n:ℝ)/2 ≤ ‖a‖⁻¹ := by linarith
    have ht := (le_inv_comm₀ (by positivity) hp).mp hh
    simpa [inv_div] using ht
  refine ⟨hu,?_⟩
  rw [show a - (n:ℂ)⁻¹ = a * ((n:ℂ)-a⁻¹) / n by field_simp,
    norm_div,norm_mul,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hu he (norm_nonneg _) (by positivity)) hn'.le).trans_eq ?_
  ring

end LeanLibrary.ParabolicCorrespondence

module

public import LeanLibrary.ComplexDynamics.TurnQuotient.Chord

/-! TurnQuotient — Control. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TurnQuotient

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.LogarithmicRotation
variable {s z a b : ℂ}

structure Control (B : ℝ) : Prop where
  bound : 1 ≤ B
  rot : ∀ {z}, ‖z‖ ≤ 2 → ‖turn z‖ ≤ B
  small : ∀ {z}, ‖z‖ ≤ 2 → ‖turn z-1‖ ≤ ‖z‖ * B
  upper : ∀ {z}, ‖z‖ ≤ 3/4 → ‖chord z‖ ≤ B
  lower : ∀ {z}, ‖z‖ ≤ 3/4 → ‖(chord z)⁻¹‖ ≤ B
  vary : ∀ {z}, ‖z‖ ≤ 3/4 → ‖chord z-chord 0‖ ≤ ‖z‖ * B

theorem control : ∃ B, Control B := by
  have ha : AnalyticOnNhd ℂ chord univ := turn_jet.1.dslope _
  have hb : ContinuousOn (fun z => (chord z)⁻¹) (closedBall 0 (3/4)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact ((ha z trivial).continuousAt.inv₀ (chord_nz (by linarith))).continuousWithinAt
  have hc := isCompact_closedBall (0:ℂ) 2
  obtain ⟨b₁,h₁⟩ := hc.exists_bound_of_continuousOn (turn_jet.1.continuousOn.mono (subset_univ _))
  obtain ⟨b₂,h₂⟩ := hc.exists_bound_of_continuousOn (ha.continuousOn.mono (subset_univ _))
  obtain ⟨b₃,h₃⟩ := hc.exists_bound_of_continuousOn ((ha.dslope 0).continuousOn.mono (subset_univ _))
  obtain ⟨b₄,h₄⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hb
  obtain ⟨B,h₀,h₁',h₂',h₃',h₄'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop b₁).and ((eventually_ge_atTop b₂).and
    ((eventually_ge_atTop b₃).and (eventually_ge_atTop b₄))))).exists
  have hh {z : ℂ} (hz : ‖z‖ ≤ 2) : z ∈ closedBall (0:ℂ) 2 := by simpa using hz
  refine ⟨B,h₀,fun {_} hz => (h₁ _ (hh hz)).trans h₁',?_,
    fun {_} hz => (h₂ _ (hh (hz.trans (by norm_num)))).trans h₂',?_,?_⟩
  · intro z hz
    rw [← chord_identity,norm_mul]
    exact mul_le_mul_of_nonneg_left ((h₂ _ (hh hz)).trans h₂') (norm_nonneg _)
  · intro z hz
    exact (h₄ z (by simpa using hz)).trans h₄'
  intro z hz
  rw [← sub_smul_dslope,sub_zero,norm_smul]
  exact mul_le_mul_of_nonneg_left ((h₃ _ (hh (hz.trans (by norm_num)))).trans h₃') (norm_nonneg _)

end LeanLibrary.TurnQuotient

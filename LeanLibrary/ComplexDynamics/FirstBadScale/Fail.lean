module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Defs

public section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

theorem tail_failure {g : ℂ → ℂ} (h : ¬ uniformTails g) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ ∀ T : ℝ, 0 < T → ¬ smallTail g T ε := by
  -- BEGIN PROOF
  classical
  unfold uniformTails at h
  push_neg at h
  obtain ⟨ε₀, hpos, hfail⟩ := h
  refine ⟨min ε₀ (η / 2), lt_min hpos (by positivity),
    (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro T hT htail
  exact hfail T hT (tail_mono htail (min_le_left _ _))
  -- END PROOF

end LeanLibrary.FirstBadScale

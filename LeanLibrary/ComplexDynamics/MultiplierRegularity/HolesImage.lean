module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem holes_image {c : ℂ} {p : ℕ} {z d : ℕ → ℂ} {t s : ℝ}
    (h : Cycle c p z d) (hd : ‖d p‖ ≤ 1) (hs : 0 < s)
    (hi : ∀ i < p, MapsTo (quadraticMap c) (ball (z i) (t * ‖d i‖))
      (ball (z (i+1)) (s * ‖d (i+1)‖))) :
    MapsTo (quadraticMap c) (holes p z (fun i => ‖d i‖) t)
      (holes p z (fun i => ‖d i‖) s) := by
  -- BEGIN PROOF
  intro w hw
  simp only [holes, Set.mem_iUnion, Finset.mem_range] at hw ⊢
  obtain ⟨i, hip, hwi⟩ := hw
  have hnext := hi i hip hwi
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hip) with hlt | heq
  · exact ⟨i + 1, hlt, hnext⟩
  · have heq' : i + 1 = p := heq
    rw [heq', h.close] at hnext
    have hr : s * ‖d p‖ ≤ s * ‖d 0‖ := by
      rw [h.start, norm_one]
      exact mul_le_mul_of_nonneg_left hd hs.le
    exact ⟨0, h.pos, ball_subset_ball hr hnext⟩
  -- END PROOF

end LeanLibrary.MultiplierRegularity

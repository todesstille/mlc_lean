module

public import LeanLibrary.ComplexDynamics.AbelSeam.Glue

/-! Weighted growth and Lipschitz bounds for the solution of the additive jump problem. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

def weight (z : ℂ) : ℝ := 1+‖z‖

theorem weight_ge (z : ℂ) : 1 ≤ weight z := le_add_of_nonneg_right (norm_nonneg _)

theorem weight_pos (z : ℂ) : 0 < weight z := one_pos.trans_le (weight_ge _)

theorem norm_midpoint : ‖midpoint‖ = 1/2 := by norm_num [midpoint]

def cost : ℝ := 2*factor+2

theorem cost_ge : 2 ≤ cost := by unfold cost; linarith [factor_nonneg]

theorem cost_pos : 0 < cost := by linarith [cost_ge]

theorem Data.solve_bound (h : Data g M) (hz : z ∈ strip) :
    ‖solve g z‖ ≤ cost*M*weight z := by
  have hn := h.nonneg
  have hw := weight_ge z
  have ht := mul_le_mul_of_nonneg_left hw hn
  have hb {w : ℂ} (hm : w ∈ middle) (hu : ‖w‖ ≤ ‖z‖ + 1) :
      ‖center g w‖ ≤ factor*M*(2*weight z) :=
    (h.center_bound hm).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by rw [norm_midpoint,weight]; linarith [norm_nonneg z]))
      (mul_nonneg factor_nonneg hn))
  unfold cost
  rcases strip_cases hz with hm|⟨hs,hp⟩|⟨hs,hp⟩
  · rw [h.solve_middle hm]
    linarith [hb hm (by linarith)]
  · rw [h.solve_left hs hp]
    exact (norm_sub_le _ _).trans (by
      linarith [hb hp (by simpa using norm_add_le z 1),h.bound z hs])
  · rw [h.solve_right hs hp]
    exact (norm_add_le _ _).trans (by
      linarith [hb hp (by simpa using norm_sub_le z 1),h.bound _ hs])

theorem Data.solve_estimate (h : Data g M) {N : ℝ} (hd : ∀ w ∈ seam, ‖deriv g w‖ ≤ N)
    (hz : z ∈ strip) :
    DifferentiableAt ℂ (solve g) z ∧ ‖deriv (solve g) z‖ ≤ factor*M + N := by
  have hc {w : ℂ} (hm : w ∈ middle) :=
    (h.center_estimate hm).1.differentiableAt.hasDerivAt
  have hg {w : ℂ} (hs : w ∈ seam) := (h.analytic _ hs).differentiableAt.hasDerivAt
  have ha := (hasDerivAt_id' z).add_const 1
  have hs := (hasDerivAt_id' z).sub_const 1
  rcases strip_cases hz with hm|⟨hl,hp⟩|⟨hr,hp⟩
  · have he := (hc hm).congr_of_eventuallyEq (f₁ := solve g)
      (eventually_of_mem (middle_open.mem_nhds hm) fun _ hx => h.solve_middle hx)
    have hn := (norm_nonneg _).trans (hd 0 (by norm_num [seam]))
    exact ⟨he.differentiableAt,he.deriv ▸ (h.center_estimate hm).2.trans (le_add_of_nonneg_right hn)⟩
  · have he := (((hc hp).comp z ha).sub (hg hl)).congr_of_eventuallyEq (f₁ := solve g) (by
      filter_upwards [seam_open.mem_nhds hl,ha.continuousAt (middle_open.mem_nhds hp)] with x hx hx'
      exact h.solve_left hx hx')
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,mul_one]
    exact (norm_sub_le _ _).trans (add_le_add (h.center_estimate hp).2 (hd _ hl))
  · have he := (((hc hp).comp z hs).add ((hg hr).comp z hs)).congr_of_eventuallyEq
      (f₁ := solve g) (by
        filter_upwards [hs.continuousAt (seam_open.mem_nhds hr),
          hs.continuousAt (middle_open.mem_nhds hp)] with x hx hx'
        exact h.solve_right hx hx')
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,mul_one,mul_one]
    exact (norm_add_le _ _).trans (add_le_add (h.center_estimate hp).2 (hd _ hr))

end LeanLibrary.AbelSeam

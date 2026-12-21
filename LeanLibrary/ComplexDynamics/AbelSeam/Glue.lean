module

public import LeanLibrary.ComplexDynamics.AbelSeam.Jump

/-! A normalized right inverse to the first difference on a vertical strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

def middle : Set ℂ := {z | -(3/16) < z.re ∧ z.re < 1+3/16}

def center (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  transform (if z.re < 1/2 then -(1/4) else 1/4) g z / jump 0

theorem middle_open : IsOpen middle :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem middle_convex : Convex ℝ middle :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

theorem select_pane (hz : z ∈ middle) :
    |(if z.re < 1/2 then -(1/4:ℝ) else 1/4)| ≤ 1/4 ∧
    z ∈ pane (if z.re < 1/2 then -(1/4) else 1/4) := by
  obtain ⟨hl,hu⟩ := hz
  split
  · exact ⟨left_ok,by constructor <;> linarith⟩
  · exact ⟨right_ok,by constructor <;> linarith⟩

theorem Data.center_left (h : Data g M) (hz : z ∈ pane (-(1/4))) :
    center g z = transform (-(1/4)) g z / jump 0 := by
  unfold center
  split
  · rfl
  · obtain ⟨hl,hu⟩ := hz
    rw [overlap h ⟨hl,hu⟩ (by constructor <;> linarith)]

theorem Data.center_right (h : Data g M) (hz : z ∈ pane (1/4)) :
    center g z = transform (1/4) g z / jump 0 := by
  unfold center
  split
  · obtain ⟨hl,hu⟩ := hz
    rw [overlap h (by constructor <;> linarith) ⟨hl,hu⟩]
  · rfl

theorem center_midpoint (g : ℂ → ℂ) : center g midpoint = 0 := by
  simp [center,transform,diffKernel]

theorem Data.center_diff (h : Data g M) (hz : z ∈ core) :
    center g (z+1) - center g z = g z := by
  obtain ⟨hl,hr⟩ := core_panes hz
  rw [h.center_right hr,h.center_left hl,← sub_div,variable_jump h hz,
    jump_constant hz,mul_div_cancel_right₀ _ jump_ne]

theorem Data.center_sub (h : Data g M) {N : ℝ} (hf : Data f N) (hz : z ∈ middle) :
    center (fun u => g u - f u) z = center g z - center f z := by
  unfold center
  rw [transform_sub h hf (select_pane hz).1 (select_pane hz).2,sub_div]

def factor : ℝ := (kernel_estimate.choose * ∫ t : ℝ, decay t) / ‖jump 0‖

theorem factor_nonneg : 0 ≤ factor :=
  div_nonneg (mul_nonneg kernel_estimate.choose_spec.1.le
    (integral_nonneg fun t => (decay_pos t).le)) (norm_nonneg _)

theorem Data.center_estimate (h : Data g M) (hz : z ∈ middle) :
    AnalyticAt ℂ (center g) z ∧ ‖deriv (center g) z‖ ≤ factor*M := by
  have aux {a : ℝ} (ha : |a| ≤ 1/4) (hp : z ∈ pane a)
      (he : ∀ w ∈ pane a, center g w = transform a g w / jump 0) :
      AnalyticAt ℂ (center g) z ∧ ‖deriv (center g) z‖ ≤ factor*M := by
    have hu : center g =ᶠ[𝓝 z] fun w => transform a g w / jump 0 :=
      eventually_of_mem ((pane_open _).mem_nhds hp) he
    refine ⟨((h.transform_analytic ha z hp).div analyticAt_const jump_ne).congr hu.symm,?_⟩
    rw [hu.deriv_eq,deriv_div_const,norm_div,factor,div_mul_eq_mul_div, mul_comm _ M]
    exact div_le_div_of_nonneg_right
      (transform_deriv ha hp kernel_estimate.choose_spec (h.line ha) (h.on_line ha)).2 (norm_nonneg _)
  have he := (select_pane hz).2
  split at he
  · exact aux left_ok he (fun _ hw => h.center_left hw)
  · exact aux right_ok he (fun _ hw => h.center_right hw)

theorem Data.center_bound (h : Data g M) (hz : z ∈ middle) :
    ‖center g z‖ ≤ factor*M*‖z-midpoint‖ := by
  have hm : midpoint ∈ middle := by norm_num [middle,midpoint]
  simpa only [center_midpoint,sub_zero] using middle_convex.norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => (h.center_estimate hw).1.differentiableAt)
    (fun _ hw => (h.center_estimate hw).2) hm hz

def strip : Set ℂ := {z | -(1/3) < z.re ∧ z.re < 1+1/3}

theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem strip_convex : Convex ℝ strip :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

theorem seam_open : IsOpen seam :=
  isOpen_lt continuous_re.abs continuous_const

theorem seam_iff : z ∈ seam ↔ -(1/3) < z.re ∧ z.re < 1/3 := abs_lt (a := z.re) (b := 1/3)

theorem seam_strip (hz : z ∈ seam) : z ∈ strip ∧ z+1 ∈ strip := by
  obtain ⟨hl,hu⟩ := seam_iff.mp hz
  simp only [strip,mem_ofPred_eq,add_re,one_re]
  constructor <;> constructor <;> linarith

theorem strip_cases (hz : z ∈ strip) :
    z ∈ middle ∨ (z ∈ seam ∧ z+1 ∈ middle) ∨ (z-1 ∈ seam ∧ z-1 ∈ middle) := by
  obtain ⟨hl,hu⟩ := hz
  simp only [middle,mem_ofPred_eq,add_re,one_re,sub_re,seam_iff]
  rcases le_or_gt z.re (-(3/16)) with he|he
  · right; left; constructor <;> constructor <;> linarith
  rcases lt_or_ge z.re (1+3/16) with ho|ho
  · exact .inl ⟨he,ho⟩
  right; right; constructor <;> constructor <;> linarith

def solve (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.re < 0 then center g (z+1) - g z
  else if 1 < z.re then center g (z-1) + g (z-1)
  else center g z

theorem Data.solve_middle (h : Data g M) (hz : z ∈ middle) : solve g z = center g z := by
  obtain ⟨hl,hu⟩ := hz
  unfold solve
  split
  · linear_combination h.center_diff (z := z) (by unfold core; exact abs_lt.mpr ⟨hl,by linarith⟩)
  split
  · have he := h.center_diff (z := z-1) (by simp only [core,mem_ofPred_eq,abs_lt,sub_re,one_re]; constructor <;> linarith)
    rw [sub_add_cancel] at he
    linear_combination -he
  · rfl

theorem Data.solve_diff (h : Data g M) (hz : z ∈ seam) :
    solve g (z+1) - solve g z = g z := by
  obtain ⟨hl,hu⟩ := seam_iff.mp hz
  unfold solve
  rw [add_re,one_re,ite_eq_right (by linarith : ¬z.re+1 < 0),
    ite_eq_right (by linarith : ¬1 < z.re),add_sub_cancel_right]
  rcases lt_trichotomy z.re 0 with he|he|he
  · rw [ite_eq_left he,ite_eq_right (by linarith : ¬1 < z.re+1)]; ring
  · rw [ite_eq_right (by linarith : ¬z.re < 0),ite_eq_right (by linarith : ¬1 < z.re+1)]
    exact h.center_diff (by norm_num [core,he])
  · rw [ite_eq_right he.not_gt,ite_eq_left (by linarith : 1 < z.re+1)]; ring

theorem Data.solve_left (h : Data g M) (hz : z ∈ seam) (hp : z+1 ∈ middle) :
    solve g z = center g (z+1) - g z := by
  rw [← h.solve_middle hp,← h.solve_diff hz]; ring

theorem Data.solve_right (h : Data g M) (hz : z-1 ∈ seam) (hp : z-1 ∈ middle) :
    solve g z = center g (z-1) + g (z-1) := by
  rw [← h.solve_middle hp,← h.solve_diff hz,sub_add_cancel]; ring

theorem Data.solve_sub (h : Data g M) {N : ℝ} (hf : Data f N) (hz : z ∈ strip) :
    solve (fun u => g u - f u) z = solve g z - solve f z := by
  rcases strip_cases hz with hm|⟨hs,hp⟩|⟨hs,hp⟩
  · rw [(h.sub hf).solve_middle hm,h.solve_middle hm,hf.solve_middle hm,h.center_sub hf hm]
  · rw [(h.sub hf).solve_left hs hp,h.solve_left hs hp,hf.solve_left hs hp,h.center_sub hf hp]; ring
  · rw [(h.sub hf).solve_right hs hp,h.solve_right hs hp,hf.solve_right hs hp,h.center_sub hf hp]; ring

end LeanLibrary.AbelSeam

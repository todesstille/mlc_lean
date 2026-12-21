module

public import LeanLibrary.ComplexDynamics.ExteriorChart.Derivative

/-! Exact normal form at infinity for the Inou–Shishikura family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

/-- In the coordinate z = -4/w the critical value is 27. -/
def F (h : ℂ → ℂ) (z : ℂ) := -4 / h (-4 / z)

def Q (u : ℂ) := (u+1)^6 / (u * (u-1)^4)

theorem model_identity (hu : 1 < ‖u‖) : -4 / model (L u) = Q u := by
  have hn : 1 + u ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hu
    exact hu.false
  have hh : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : u - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; linarith))
  have hi : 1 + L u = (u-1)^2 / (1+u)^2 := by
    unfold L
    field_simp
    ring
  rw [model, hi, L, Q]
  field_simp
  ring

theorem normal_form (h : Represents f φ) (hz : 12.5 ≤ ‖z‖) :
    F f z = Q (source φ z) := by
  have hs := source_outside h.normal hz
  have hm : L (source φ z) ∈ domainV := mem_insert_of_mem _ (mem_image_of_mem L hs)
  rw [F,← source_eval h.normal hz,show f (φ (L (source φ z))) = model (L (source φ z))
    from h.equation hm, model_identity (ellipse_unit hs)]

theorem normal_germ (h : Represents f φ) (hz : 12.5 < ‖z‖) :
    F f =ᶠ[𝓝 z] Q ∘ source φ := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)]
    with u hu using normal_form h (le_of_lt hu)

theorem Q_analytic (hu : 1 < ‖u‖) : AnalyticAt ℂ Q u := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans hu)
  have h1 := sub_ne_zero.mpr (ne_of_apply_ne norm (show ‖u‖ ≠ ‖(1:ℂ)‖ by rw [norm_one]; linarith))
  exact ((analyticAt_id.fun_add analyticAt_const).pow 6).fun_div
    (analyticAt_id.fun_mul ((analyticAt_id.fun_sub analyticAt_const).pow 4))
    (mul_ne_zero hn (pow_ne_zero 4 h1))

theorem F_analytic (h : Represents f φ) (hz : 12.5 < ‖z‖) : AnalyticAt ℂ (F f) z :=
  ((Q_analytic (ellipse_unit (source_outside h.normal hz.le))).comp
    (source_analytic h.normal hz.le)).congr (normal_germ h hz).symm

theorem F_deriv (h : Represents f φ) (hz : 12.5 < ‖z‖) :
    deriv (F f) z = deriv Q (source φ z) * deriv (source φ) z := by
  rw [(normal_germ h hz).deriv_eq, deriv_comp z
    (Q_analytic (ellipse_unit (source_outside h.normal hz.le))).differentiableAt
    (source_analytic h.normal hz.le).differentiableAt]

end LeanLibrary.ExteriorChart

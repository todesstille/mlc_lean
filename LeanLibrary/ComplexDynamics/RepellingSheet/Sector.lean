module

public import LeanLibrary.ComplexDynamics.RepellingSheet.Range

/-! The two physical inverse sheets and their sector at the other critical point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingSheet

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- The selected inverse in the original dynamical plane. -/
def pre (u : ℂ) := solve u ^ 2

theorem pre_analytic : AnalyticOnNhd ℂ pre base := fun _ hu => (inverse_analytic _ hu).pow 2

theorem pre_equation (hu : u ∈ base) : model (pre u) = u^2 := by
  calc
    _ = cover (solve u)^2 := by unfold model pre cover;ring
    _ = _ := by rw [(solves hu).2]

theorem pre_injective : InjOn pre base := by
  intro u hu v hv he
  have hx := (solves hu).1.1
  have hy := (solves hv).1.1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
  · exact (solves hu).2.symm.trans ((congrArg cover hh).trans (solves hv).2)
  · rw [hh,neg_re] at hx
    linarith

theorem positive_re (hu : u ∈ base) : 0 < (solve u).re := (solves hu).1.1

theorem sign_im (hu : u ∈ base) :
    u.im = (solve u).im * (1+3*(solve u).re^2-(solve u).im^2) :=
  (congrArg Complex.im (solves hu).2.symm).trans (cover_parts (solve u)).2

theorem primary (hu : 0 < u.re) : -1/3 < (pre u).re := by
  have hm : u ∈ base := Or.inl hu
  have hh : 0 < (cover (solve u)).re := by rwa [(solves hm).2]
  rw [(cover_parts _).1] at hh
  have hx := pos_of_mul_pos_right hh (positive_re hm).le
  rw [pre,pow_two,mul_re]
  nlinarith

theorem pre_slit (hu : u ∈ base) : 1+pre u ∈ slitPlane := by
  have hx := positive_re hu
  rw [mem_slitPlane_iff,pre,pow_two,add_re,add_im,one_re,one_im,mul_re,mul_im]
  by_cases hh : (solve u).im = 0
  · left;rw [hh];nlinarith
  · right
    rw [zero_add,mul_comm (solve u).im,← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hx.ne' hh)

theorem angle (hv : v ∈ chamber) :
    -‖1+v^2‖ < 2*(1+v^2).re := by
  have hn := norm_nonneg (1+v^2)
  rcases lt_or_ge 0 (1+v^2).re with hp|hp
  · linarith
  have ht := normSq_eq_norm_sq (1+v^2)
  rw [normSq_apply] at ht
  have hl : (2*(1+v^2).re)^2 < ‖1+v^2‖^2 := by
    have hc := hv.2
    have hx := hv.1
    rw [← ht]
    simp only [pow_two,add_re,add_im,one_re,one_im,mul_re,mul_im] at hp ⊢
    have h1 := mul_le_mul_of_nonneg_right hc.le
      (show 0 ≤ v.im^2-1-v.re^2 by nlinarith)
    have h2 := mul_lt_mul_of_pos_right (show v.im^2 < 3+3*v.re^2 by linarith)
      (sq_pos_of_pos hx)
    linarith
  nlinarith

def root (u : ℂ) := Complex.sqrt (1+pre u)

theorem root_sq (u : ℂ) : root u ^ 2 = 1+pre u := Complex.sq_sqrt _

theorem root_analytic : AnalyticOnNhd ℂ root base := by
  intro u hu
  exact (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (pre_slit hu)).comp
    (f := fun z => 1+pre z) (analyticAt_const.add (pre_analytic _ hu))

theorem root_argument (hu : u ∈ base) :
    0 < (root u).re ∧ (root u).im^2 < 3*(root u).re^2 := by
  refine ⟨(Complex.sqrt_re_pos_iff _).mpr (pre_slit hu),?_⟩
  have ht := angle (solves hu).1
  change -‖1+pre u‖ < 2*(1+pre u).re at ht
  rw [← root_sq,norm_pow,← normSq_eq_norm_sq,normSq_apply,pow_two,mul_re] at ht
  linarith

theorem root_ne (hu : u ∈ base) : root u ≠ 1 := by
  intro he
  have hh := root_sq u
  rw [he,one_pow] at hh
  have ht : solve u = 0 := sq_eq_zero_iff.mp (add_eq_left.mp hh.symm)
  have hn := positive_re hu
  rw [ht,zero_re] at hn
  exact lt_irrefl _ hn

theorem sign_pre (hu : u ∈ base) : 0 ≤ (pre u).im * u.im := by
  rw [sign_im hu,pre,pow_two,mul_im]
  have hx := positive_re hu
  have hm := sub_pos.mpr (solves hu).1.2
  rw [show ((solve u).re*(solve u).im + (solve u).im*(solve u).re) *
      ((solve u).im * (1+3*(solve u).re^2-(solve u).im^2)) =
      2*(solve u).re*(solve u).im^2*(1+3*(solve u).re^2-(solve u).im^2) by ring]
  positivity

end LeanLibrary.RepellingSheet

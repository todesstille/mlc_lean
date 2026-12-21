module

public import LeanLibrary.ComplexDynamics.PetalMotion.Result

/-! Uniformizing both sheets by the polynomial v ↦ v³ + v. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingSheet

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- In the physical plane the projection is u². The corresponding
coordinate at infinity is −4/u². -/
def cover (v : ℂ) := v^3+v

def chamber := {v : ℂ | 0 < v.re ∧ v.im^2 < 1+3*v.re^2}

/-- One slit on the negative real ray and one finite vertical slit. -/
def base := {u : ℂ | 0 < u.re ∨ (u.im ≠ 0 ∧ (u.re ≠ 0 ∨ 4/27 < u.im^2))}

theorem chamber_open : IsOpen chamber :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
    (isOpen_lt (show Continuous (fun z : ℂ => z.im^2) by fun_prop)
      (show Continuous (fun z : ℂ => 1+3*z.re^2) by fun_prop))

theorem base_open : IsOpen base :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).union
    ((isOpen_ne_fun continuous_im (continuous_const (y := (0:ℝ)))).inter
      ((isOpen_ne_fun continuous_re (continuous_const (y := (0:ℝ)))).union
        (isOpen_lt (continuous_const (y := (4/27:ℝ))) (continuous_im.pow 2))))

theorem cover_parts (v : ℂ) :
    (cover v).re = v.re*(1+v.re^2-3*v.im^2) ∧
    (cover v).im = v.im*(1+3*v.re^2-v.im^2) := by
  simp only [cover,pow_succ,pow_zero,mul_re,mul_im,add_re,add_im,one_re,one_im]
  constructor <;> ring

theorem cover_same_sign (hu : u ∈ chamber) (hv : v ∈ chamber)
    (he : cover u = cover v) : 0 ≤ u.im*v.im := by
  have hh := congrArg Complex.im he
  rw [(cover_parts u).2,(cover_parts v).2] at hh
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hu.2)
  rw [mul_right_comm,hh,mul_right_comm]
  exact mul_nonneg (mul_self_nonneg _) (sub_pos.mpr hv.2).le

theorem cover_injective : InjOn cover chamber := by
  intro u hu v hv he
  have h : (u-v)*(1+u^2+u*v+v^2) = 0 := by
    rw [show (u-v)*(1+u^2+u*v+v^2) = cover u-cover v by unfold cover;ring,he,sub_self]
  rcases mul_eq_zero.mp h with hh|hh
  · exact sub_eq_zero.mp hh
  have him := congrArg Complex.im hh
  simp only [add_im,pow_two,mul_im,one_im,zero_im] at him
  have hu' := hu.1
  have hv' := hv.1
  have hm := cover_same_sign hu hv he
  have hs : u.im = 0 ∧ v.im = 0 := by
    have H : u.im*(2*u.re+v.re) = -(v.im*(u.re+2*v.re)) := by linarith
    have H' : (u.im*v.im)*(2*u.re+v.re)*(u.re+2*v.re) =
        -(v.im*(u.re+2*v.re))^2 := by rw [mul_right_comm u.im,H];ring
    have hp : 0 ≤ (u.im*v.im)*(2*u.re+v.re)*(u.re+2*v.re) := by positivity
    rw [H'] at hp
    have h0 : v.im*(u.re+2*v.re) = 0 := by nlinarith
    rw [h0,neg_zero] at H
    exact ⟨(mul_eq_zero.mp H).resolve_right (by positivity),
      (mul_eq_zero.mp h0).resolve_right (by positivity)⟩
  have hr := congrArg Complex.re hh
  simp only [add_re,pow_two,mul_re,one_re,zero_re,hs.1,hs.2,mul_zero,sub_zero] at hr
  exfalso
  exact (ne_of_gt (by positivity : 0 < 1+u.re*u.re+u.re*v.re+v.re*v.re)) hr

theorem cover_maps : MapsTo cover chamber base := by
  intro v hv
  obtain ⟨hx,hy⟩ := hv
  rcases lt_or_ge 0 (cover v).re with hp|hp
  · exact Or.inl hp
  rw [(cover_parts v).1] at hp
  have hh : 1+v.re^2-3*v.im^2 ≤ 0 := nonpos_of_mul_nonpos_right hp hx
  refine Or.inr ⟨?_,or_iff_not_imp_left.mpr fun he => ?_⟩
  · rw [(cover_parts v).2]
    exact mul_ne_zero (fun h => by rw [h] at hh;nlinarith) (sub_pos.mpr hy).ne'
  · have hu := not_not.mp he
    rw [(cover_parts v).1] at hu
    have he' := (mul_eq_zero.mp hu).resolve_left hx.ne'
    have h1 : 1/3 < v.im^2 := by nlinarith
    have h2 : (2/3:ℝ) < 1+3*v.re^2-v.im^2 := by nlinarith
    rw [(cover_parts v).2,mul_pow]
    have h3 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos (sub_pos.mpr hy))
    nlinarith

theorem boundary (hv : v ∈ closure chamber) (hu : cover v ∈ base) : v ∈ chamber := by
  have h1 : 0 ≤ v.re :=
    closure_minimal (fun _ (hz : _ ∈ chamber) => hz.1.le)
      (isClosed_le (continuous_const (y := (0:ℝ))) continuous_re) hv
  have h2 : v.im^2 ≤ 1+3*v.re^2 :=
    closure_minimal (fun _ (hz : _ ∈ chamber) => hz.2.le)
      (isClosed_le (show Continuous (fun z : ℂ => z.im^2) by fun_prop)
        (show Continuous (fun z : ℂ => 1+3*z.re^2) by fun_prop)) hv
  rw [base,mem_ofPred_eq,(cover_parts v).1,(cover_parts v).2] at hu
  constructor
  · refine lt_of_le_of_ne h1 fun he => ?_
    rw [← he] at h2 hu
    simp only [zero_mul,lt_self_iff_false,ne_eq,not_true_eq_false,
      false_or,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hu
    have hh := mul_nonneg (sq_nonneg (1-3*v.im^2)) (show 0 ≤ 4-3*v.im^2 by linarith)
    linarith [hu.2]
  · refine lt_of_le_of_ne h2 fun he => ?_
    rw [he,sub_self,mul_zero] at hu
    have hm := hu.resolve_right (fun h => h.1 rfl)
    exact hm.not_ge (mul_nonpos_of_nonneg_of_nonpos h1 (by nlinarith))

end LeanLibrary.RepellingSheet

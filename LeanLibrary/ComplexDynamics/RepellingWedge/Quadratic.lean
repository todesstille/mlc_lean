module

public import LeanLibrary.ComplexDynamics.RepellingWedge.Cubic

/-! The quadratic inverse continues across the same two-sheeted domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingWedge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- The factor left after extracting the square of the sheet coordinate. -/
def factor (u : ℂ) : ℂ := (27 - project u)/4

def signedRoot (u : ℂ) := u * Complex.sqrt (factor u)

def preQ (u : ℂ) := (8/27) * (signedRoot u - 1)

def stepQ (u : ℂ) := Complex.sqrt (preQ u)

theorem factor_slit (hu : u ∈ X) : factor u ∈ slitPlane := by
  have hc := hu.2.2.1
  unfold clear at hc
  rw [mem_slitPlane_iff,factor]
  norm_num [div_re,div_im]
  by_cases hh : (project u).im = 0
  · rw [hh,abs_zero,mul_zero] at hc
    left;linarith
  · right;assumption

theorem signedRoot_sq (hu : u ∈ X) : signedRoot u ^ 2 = 1 + 27/4 * u^2 := by
  have hn := hu.1
  rw [signedRoot,mul_pow,Complex.sq_sqrt,factor,project]
  field_simp
  ring

theorem preQ_eq (hu : u ∈ X) : Qzero (preQ u) = u^2 := by
  rw [Qzero,preQ]
  linear_combination 4/27 * signedRoot_sq hu

theorem signedRoot_real (hu : u ∈ X) (hh : (signedRoot u).im = 0) :
    1 < (signedRoot u).re := by
  have he := signedRoot_sq hu
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  norm_num [sq,mul_re,mul_im,hh] at hr hi
  have hx : u.im = 0 := by
    by_contra hn
    have hh' : u.re * u.im = 0 := by linarith
    have he' := (mul_eq_zero.mp hh').resolve_right hn
    have ha := on_base hu
    rcases ha with ha | ⟨_,ha | ha⟩
    · linarith
    · contradiction
    · rw [he'] at hr
      linarith [sq_nonneg (signedRoot u).re]
  have hu' : 0 < u.re := (on_base hu).resolve_right (fun h => h.1 hx)
  have hp : 0 < (signedRoot u).re := by
    rw [signedRoot,mul_re,hx,zero_mul,sub_zero]
    exact mul_pos hu' ((Complex.sqrt_re_pos_iff _).mpr (factor_slit hu))
  rw [hx] at hr
  nlinarith [sq_pos_of_pos hu']

theorem preQ_slit (hu : u ∈ X) : preQ u ∈ slitPlane := by
  rw [mem_slitPlane_iff,preQ]
  norm_num [mul_re,mul_im]
  by_cases hh : (signedRoot u).im = 0
  · left;linarith [signedRoot_real hu hh]
  · right;assumption

theorem stepQ_pos (hu : u ∈ X) : 0 < (stepQ u).re :=
  (Complex.sqrt_re_pos_iff _).mpr (preQ_slit hu)

theorem stepQ_ne (hu : u ∈ X) : stepQ u ≠ 0 := by
  intro he;have hh := stepQ_pos hu;simp [he] at hh

theorem stepQ_projects (hu : u ∈ X) : Qzero (stepQ u ^ 2) = u^2 := by
  rw [stepQ,Complex.sq_sqrt,preQ_eq hu]

theorem stepQ_analytic : AnalyticOnNhd ℂ stepQ X := by
  intro u hu
  have hs := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane
  have hf : AnalyticAt ℂ factor u :=
    (analyticAt_const.sub (project_analytic hu.1)).div_const
  have hr : AnalyticAt ℂ signedRoot u := analyticAt_id.mul ((hs _ (factor_slit hu)).comp hf)
  have hp : AnalyticAt ℂ preQ u := analyticAt_const.mul (hr.sub analyticAt_const)
  exact (hs _ (preQ_slit hu)).comp hp

theorem stepQ_injective : InjOn stepQ X := by
  intro u hu v hv he
  have hs : u^2 = v^2 := by rw [← stepQ_projects hu,he,stepQ_projects hv]
  have hf : factor u = factor v := by rw [factor,project,hs,factor,project]
  have hp := congrArg (fun z : ℂ => z ^ 2) he
  dsimp only [stepQ] at hp
  rw [Complex.sq_sqrt,Complex.sq_sqrt,preQ,preQ,signedRoot,signedRoot,hf] at hp
  have hn : Complex.sqrt (factor v) ≠ 0 := by
    intro h;have hh := (Complex.sqrt_re_pos_iff _).mpr (factor_slit hv);simp [h] at hh
  exact mul_right_cancel₀ hn (sub_left_inj.mp
    (mul_left_cancel₀ (show (8/27:ℂ) ≠ 0 by norm_num) hp))

end LeanLibrary.RepellingWedge

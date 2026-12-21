module

public import LeanLibrary.ComplexDynamics.RepellingSheet.Result

/-! The two auxiliary disks separate the neighborhoods of the poles of Q. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingDomain

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- Exterior of the two disks through the real points ±1. -/
def separated (z : ℂ) : Prop := 1 < ‖z‖ ∧ 4*z.im^2 < 3*(‖z‖^2-1)^2

theorem norm2 (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [← normSq_eq_norm_sq,normSq_apply,pow_two,pow_two]

theorem norm2_add (z : ℂ) : ‖z+1‖^2 = ‖z‖^2+1+2*z.re := by
  rw [norm2,norm2,add_re,add_im,one_re,one_im];ring

theorem norm2_sub (z : ℂ) : ‖z-1‖^2 = ‖z‖^2+1-2*z.re := by
  rw [norm2,norm2,sub_re,sub_im,one_re,one_im];ring

theorem side {a d y : ℝ} (ha : a ≤ 4/3) (hd : 0 < a-2*d)
    (hy : a = d^2 + y^2) (hs : 4*y^2 < 3*(a-2*d)^2) : d < 0 := by
  by_contra! h
  have hh : 0 ≤ a := by linarith
  linarith [mul_nonneg h (by linarith : 0 ≤ 12*a-16*d),
    mul_nonneg hh (by linarith : 0 ≤ 4-3*a)]

theorem separated.left (hz : separated z) (hl : ‖z+1‖^2 ≤ 4/3) : z.re < -1 := by
  have he : ‖z+1‖^2 - 2*(z.re+1) = ‖z‖^2-1 := by rw [norm2_add];ring
  have hm : 0 < ‖z+1‖^2 - 2*(z.re+1) := by rw [he]; nlinarith [hz.1]
  have h := side (y := z.im) hl hm (by rw [norm2_add,norm2];ring) (he ▸ hz.2)
  linarith

theorem separated.right (hz : separated z) (hl : ‖z-1‖^2 ≤ 4/3) : 1 < z.re := by
  have he : ‖z-1‖^2 - 2*(1-z.re) = ‖z‖^2-1 := by rw [norm2_sub];ring
  have hm : 0 < ‖z-1‖^2 - 2*(1-z.re) := by rw [he]; nlinarith [hz.1]
  have h := side (y := z.im) hl hm (by rw [norm2_sub,norm2];ring) (he ▸ hz.2)
  linarith

theorem separated.norm_Q (hz : separated z) :
    ‖Q z‖ * (‖z‖ * (‖z-1‖^2)^2) = (‖z+1‖^2)^3 := by
  have hn : z-1 ≠ 0 := by
    intro he
    have hh := hz.1
    rw [sub_eq_zero.mp he,norm_one] at hh
    exact lt_irrefl _ hh
  have h0 := zero_lt_one.trans hz.1
  have h1 := norm_pos_iff.mpr hn
  rw [Q,norm_div,norm_pow,norm_mul,norm_pow,
    ← pow_mul,← pow_mul,div_mul_cancel₀ _ (by positivity)]

end LeanLibrary.RepellingDomain

module

public import LeanLibrary.ComplexDynamics.RepellingDomain.Ratios

/-! Excluding the inflated ellipse by polynomial inequalities on four real intervals. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingDomain

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- The ellipse at outer radius 5/4 in the exterior chart. -/
def inflated : Set ℂ := {z | ((z.re+0.18)/1.505)^2 + (z.im/1.345)^2 ≤ 1}

theorem ellipse_subset : ellipse ⊆ inflated := by
  intro z hz
  change ((z.re+0.18)/1.24)^2+(z.im/1.04)^2 ≤ 1 at hz
  change ((z.re+0.18)/1.505)^2 + (z.im/1.345)^2 ≤ 1
  ring_nf at hz ⊢
  linarith [sq_nonneg (z.re+0.18),sq_nonneg z.im]

theorem inflated_re (hz : z ∈ inflated) : -1.685 ≤ z.re ∧ z.re ≤ 1.325 := by
  change ((z.re+0.18)/1.505)^2 + (z.im/1.345)^2 ≤ 1 at hz
  ring_nf at hz
  constructor <;> nlinarith [sq_nonneg z.im]

theorem inflated_norm (hz : z ∈ inflated) : ‖z‖^2 ≤ 3 := by
  obtain ⟨hl,hr⟩ := inflated_re hz
  change ((z.re+0.18)/1.505)^2 + (z.im/1.345)^2 ≤ 1 at hz
  ring_nf at hz
  rw [norm2]
  linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem exclusion (h : separated z) (hp : 4/9 ≤ ‖z-1‖^2) (hm : 1.13^2 ≤ ‖z+1‖^2) :
    z ∉ inflated := by
  intro hz
  obtain ⟨hl,hr⟩ := inflated_re hz
  change ((z.re+0.18)/1.505)^2 + (z.im/1.345)^2 ≤ 1 at hz
  ring_nf at hz
  rw [norm2_sub,norm2] at hp
  rw [norm2_add,norm2] at hm
  obtain ⟨hs,hd⟩ := h
  have hh : 1 < ‖z‖^2 := by nlinarith
  rcases le_or_gt z.re (-1.01) with h1|h1
  · linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)]
  rcases le_or_gt 1.145 z.re with h2|h2
  · linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hr)]
  rcases le_or_gt z.re 1 with h3|h3
  · have hk : ‖z‖^2 ≤ 2.29 := by
      rw [norm2]
      linarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h3)]
    have hu := mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hk)
    rcases le_or_gt (-1) z.re with h4|h4
    · have h5 : ‖z‖^2-1 ≤ z.im^2 := by rw [norm2];nlinarith
      linarith
    have h5 : 1.27 ≤ z.im^2 := by
      linarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h4.le)]
    linarith
  · have hk : ‖z‖^2 ≤ 1.73 := by
      rw [norm2]
      linarith [mul_nonneg (sub_nonneg.mpr h3.le) (sub_nonneg.mpr h2.le)]
    have hu := mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hk)
    have h5 : 0.42 ≤ z.im^2 := by
      linarith [mul_nonneg (sub_nonneg.mpr h3.le) (sub_nonneg.mpr h2.le)]
    linarith

end LeanLibrary.RepellingDomain

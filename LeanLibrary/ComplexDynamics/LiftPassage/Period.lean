module

public import LeanLibrary.ComplexDynamics.SeamTime.Result

/-! A return to a translated seam can involve at most one period. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

theorem displacement (c : Chain h a W z u n) :
    ‖u n-W z-(n:ℂ)‖ ≤ (n:ℝ)/4 := by
  have he (i : ℕ) (hi : i ∈ Finset.range n) : ‖u (i+1)-u i-1‖ ≤ 1/4 := by
    rw [Finset.mem_range] at hi
    rw [c.orbit i hi,sub_sub]
    exact c.shift i hi
  have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum he)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,c.init,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  exact hh.trans (by linarith)

theorem deck_width (m : Control h a R ρ W) (hk : k ≠ 0) :
    a⁻¹.re ≤ |((k:ℂ)/a).re| ∧ ‖(k:ℂ)/a‖ ≤ 2 * |((k:ℂ)/a).re| :=
  ⟨(le_abs_self _).trans (pole_large _ hk),
    by linarith [m.start.angle.pole_slope k,norm_le_abs_re_add_abs_im ((k:ℂ)/a)]⟩

theorem height_difference (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ) ≤ a⁻¹.re) (hw : w ∈ strip) (he : u n = W w + k/a) (hk : k ≠ 0) :
    ‖z-w‖ ≤ 4 * |((k:ℂ)/a).re| := by
  obtain ⟨hl,hu⟩ := deck_width m hk
  have ht := displacement c
  rw [he,show W w+(k:ℂ)/a-W z-(n:ℂ) = (k:ℂ)/a - n - (W z-W w) by ring] at ht
  have hd := norm_sub_norm_le (W z-W w) ((k:ℂ)/a - n)
  rw [norm_sub_rev (W z-W w)] at hd
  have hb := norm_sub_le ((k:ℂ)/a) (n:ℂ)
  rw [norm_natCast] at hb
  linarith [m.start.chart.lower c.mem hw,mul_le_mul_of_nonneg_right m.start.slope (norm_nonneg (z-w)),
    Nat.cast_nonneg (α := ℝ) n]

theorem period_test (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ) ≤ a⁻¹.re) (hw : w ∈ strip) (he : u n = W w + k/a) (hk : k ≠ 0) :
    k = 1 := by
  let x := ((k:ℂ)/a).re
  have hl : a⁻¹.re ≤ |x| := (deck_width m hk).1
  have hs : 64 ≤ a⁻¹.re := by
    have hu := m.start.size
    unfold precision at hu
    linarith [m.length]
  have hv : |x - n| ≤ 4+(n:ℝ)/4 + |x|/8 := by
    have ht := displacement c
    rw [he] at ht
    have hd := (abs_re_le_norm _).trans ht
    have hc := (abs_re_le_norm _).trans (m.start.chart.chord _ c.mem _ hw)
    simp only [sub_re,add_re,natCast_re,abs_le] at hd hc
    have hu : ‖z-w‖ ≤ 4 * |x| := height_difference m c hn hw he hk
    have hx : ((k:ℂ)/a).re = x := rfl
    rw [hx] at hd
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (re_strip c.mem)).1,(abs_le.mp (re_strip c.mem)).2,
      (abs_le.mp (re_strip hw)).1,(abs_le.mp (re_strip hw)).2,
      mul_le_mul_of_nonneg_right m.start.slope (norm_nonneg (z-w))]
  have hx : x = (k:ℝ)*a⁻¹.re := by simp [x,div_eq_mul_inv]
  have hp : 0 < x := by
    by_contra! hle
    rw [abs_of_nonpos hle] at hl hv
    linarith [(abs_le.mp hv).1,Nat.cast_nonneg (α := ℝ) n]
  have ht : (k:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ a⁻¹.re)
    rw [← hx]
    rw [abs_of_pos hp] at hv
    linarith [(abs_le.mp hv).2]
  have hu : (0:ℝ) < k := pos_of_mul_pos_left (hx ▸ hp) (by linarith : 0 ≤ a⁻¹.re)
  have hc : k < 2 := by exact_mod_cast ht
  have hd : 0 < k := by exact_mod_cast hu
  omega

end LeanLibrary.LiftPassage

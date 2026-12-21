module

public import LeanLibrary.ComplexDynamics.LiftPassage.Overlap

/-! Pole exclusions for a finite flight. Only the next pole needs a time estimate. -/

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

variable {p v : ℂ}

/-- The tolerances are absolute, independent of flight length. -/
structure Range (a : ℂ) (R D : ℝ) : Prop where
  sector : sector a
  size : precision ≤ D
  offset : 16*D ≤ R
  width : 32*R ≤ a⁻¹.re

theorem Range.large (b : Range a R D) : 64 ≤ D := by
  have he := b.size
  unfold precision at he
  linarith

theorem Range.real (b : Range a R D) : 64 ≤ a⁻¹.re := by
  linarith [b.large,b.offset,b.width]

theorem Range.height (b : Range a R D) : |a⁻¹.im| ≤ a⁻¹.re := by
  have he := b.sector.inverse
  rwa [abs_of_nonneg (by linarith [b.real] : 0 ≤ a⁻¹.re)] at he

theorem Range.length (b : Range a R D) : ‖a⁻¹‖ ≤ 2*a⁻¹.re := by
  have ht := norm_le_abs_re_add_abs_im a⁻¹
  rw [abs_of_nonneg (by linarith [b.real] : 0 ≤ a⁻¹.re)] at ht
  linarith [b.height]

structure Rough (R : ℝ) (n : ℕ) (z v : ℂ) : Prop where
  x : |v.re-(R+n)| ≤ 3+|z.im|/32+(n:ℝ)/4
  y : |v.im-z.im| ≤ 1+|z.im|/32+(n:ℝ)/4

theorem rough (m : Control h a R ρ W) (c : Chain h a W z u n) : Rough R n z (u n) := by
  obtain ⟨hl,hu⟩ := disk_size c.mem (m.start.chart.displacement _ c.mem) m.start.slope
  have hx := abs_le.mp ((abs_re_le_norm _).trans (displacement c))
  have hy := abs_le.mp ((abs_im_le_norm _).trans (displacement c))
  simp only [sub_re,natCast_re,sub_im,natCast_im] at hx hy
  rw [abs_le] at hl hu
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Rough.vertical (c : Rough R n z v) (p : ℂ) :
    |z.im| ≤ |v.im-p.im| + |p.im| + (1+|z.im|/32+(n:ℝ)/4) := by
  linarith [c.y,abs_sub_abs_le_abs_sub v.im p.im,abs_sub_abs_le_abs_sub z.im v.im,
    abs_sub_comm v.im z.im]

theorem Rough.origin (c : Rough R n z v) (b : Range a R D) :
    2*D ≤ ‖v‖ ∧ clear v := by
  have ht := c.vertical 0
  simp only [zero_im,sub_zero,abs_zero] at ht
  have hx := (abs_le.mp c.x).1
  constructor
  · linarith [b.offset,b.large,abs_im_le_norm v,le_abs_self v.re,abs_re_le_norm v,
      Nat.cast_nonneg (α := ℝ) n]
  · by_cases hi : 2 < |v.im|
    · exact .inr hi
    exact .inl (by linarith [b.large,b.offset,Nat.cast_nonneg (α := ℝ) n])

theorem Range.pole (b : Range a R D) (hk : k ≠ 0) (hk' : k ≠ 1) (hn : (n:ℝ) ≤ a⁻¹.re) :
    a⁻¹.re ≤ 2 * |R+n-((k:ℂ)/a).re| ∧ |((k:ℂ)/a).im| ≤ 3 * |R+n-((k:ℂ)/a).re| ∧
    3*(n:ℝ) ≤ 4 * |R+n-((k:ℂ)/a).re| := by
  have hu := b.sector.pole_slope k
  have hr : ((k:ℂ)/a).re = (k:ℝ)*a⁻¹.re := by simp [div_eq_mul_inv]
  rw [hr] at hu ⊢
  rcases lt_or_ge k 0 with hs|hs
  · have hl : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ a⁻¹.re by linarith [b.real])
    rw [abs_of_nonpos (by linarith [b.real] : (k:ℝ)*a⁻¹.re ≤ 0)] at hu
    have hh := le_abs_self (R+n-(k:ℝ)*a⁻¹.re)
    refine ⟨?_,?_,?_⟩ <;> linarith [b.offset,b.large,b.real,Nat.cast_nonneg (α := ℝ) n]
  · have hl : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ a⁻¹.re by linarith [b.real])
    rw [abs_of_nonneg (by linarith [b.real] : 0 ≤ (k:ℝ)*a⁻¹.re)] at hu
    have hh := neg_le_abs (R+n-(k:ℝ)*a⁻¹.re)
    refine ⟨?_,?_,?_⟩ <;> linarith [b.width,b.real]

theorem Rough.others (c : Rough R n z v) (b : Range a R D) (hn : (n:ℝ) ≤ a⁻¹.re)
    (hk : k ≠ 0) (hk' : k ≠ 1) : ‖a⁻¹‖ ≤ 32*‖v-(k:ℂ)/a‖ := by
  let p := (k:ℂ)/a
  obtain ⟨hl,hu,hr⟩ := b.pole hk hk' hn
  have he := abs_re_le_norm (v-p)
  have ht := abs_im_le_norm (v-p)
  rw [sub_re] at he
  rw [sub_im] at ht
  have hx : |R+n-p.re| ≤ |v.re-p.re| + |v.re-(R+n)| := by
    simpa only [sub_sub_sub_cancel_left] using abs_sub (v.re-p.re) (v.re-(R+n))
  have hy := c.vertical p
  change _ ≤ 32*‖v-p‖
  unfold p at *
  linarith [b.real,c.x,b.length]

theorem Rough.free (c : Rough R n z v) (b : Range a R D) (hn : (n:ℝ) ≤ a⁻¹.re) : corridor a v := by
  intro k hk hk'
  have hu := mul_le_mul_of_nonneg_left (c.others b hn hk hk') (norm_nonneg a)
  rw [norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr b.sector.1)] at hu
  linarith

def obstruction (a v : ℂ) (D : ℝ) : Prop := ‖v-a⁻¹‖ ≤ v.re - a⁻¹.re + 4*D

theorem Rough.obstruction_size (c : Rough R n z v) (b : Range a R D) (hn : (n:ℝ) ≤ a⁻¹.re)
    (hx : obstruction a v D) : 2*‖v-a⁻¹‖ ≤ ‖a⁻¹‖ ∧ |z.im| * ‖a‖ ≤ 6 := by
  have ht := abs_im_le_norm (v-a⁻¹)
  rw [sub_im] at ht
  have hy := c.vertical a⁻¹
  have hr := (abs_le.mp c.x).2
  have he : a⁻¹.re ≤ ‖a⁻¹‖ := (le_abs_self _).trans (abs_re_le_norm _)
  unfold obstruction at hx
  have hu : |z.im| ≤ 6*‖a⁻¹‖ := by linarith [b.width,b.offset,b.large,b.height]
  constructor
  · linarith [b.width,b.offset,b.large,b.height]
  · have hl := mul_le_mul_of_nonneg_right hu (norm_nonneg a)
    rwa [mul_assoc,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr b.sector.1),mul_one] at hl

theorem no_obstruction (b : Range a R D) (hu : ¬obstruction a v D) :
    2*D ≤ ‖v-a⁻¹‖ ∧ clear (a⁻¹-v) := by
  unfold obstruction at hu
  have ht := (abs_le.mp (abs_re_le_norm (v-a⁻¹))).1
  rw [sub_re] at ht
  refine ⟨by linarith,?_⟩
  rw [clear,sub_re,sub_im]
  by_contra! hh
  have he := norm_le_abs_re_add_abs_im (v-a⁻¹)
  rw [sub_re,sub_im,abs_sub_comm v.im] at he
  rcases le_total v.re a⁻¹.re with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at he
    linarith [b.large,hh.1,hh.2]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at he
  linarith [b.large,hh.2]

end LeanLibrary.LiftPassage

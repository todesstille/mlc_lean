module

public import LeanLibrary.ComplexDynamics.PeriodExtension.Result

/-! Part I §§6–7. Area and integrals of disjoint sheets in a logarithmic torus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodTiles

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}

/-- The first coordinate counts full returns, the second turns around zero. -/
def shift (M : ℂ) (k : ℤ × ℤ) := (k.1:ℂ)*M + (k.2:ℂ)*vertical

theorem shift_zero (M : ℂ) : shift M 0 = 0 := by simp [shift]

theorem shift_add (M : ℂ) (k j : ℤ × ℤ) :
    shift M (k+j) = shift M k + shift M j := by simp [shift];ring

theorem shift_sub (M : ℂ) (k j : ℤ × ℤ) :
    shift M (k-j) = shift M k - shift M j := by simp [shift];ring

theorem shift_re (M : ℂ) (k : ℤ × ℤ) : (shift M k).re = k.1*M.re := by
  simp [shift,vertical_re]

theorem shift_im (M : ℂ) (k : ℤ × ℤ) :
    (shift M k).im = k.1*M.im+k.2*(2*Real.pi) := by simp [shift,vertical]

theorem translate_int (he : ∀ z, F (z+M) = F z + L) (n : ℤ) (z : ℂ) :
    F (z+n*M) = F z + n*L := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z+((↑n+1:ℤ):ℂ)*M = (z+(↑n:ℂ)*M)+M by push_cast;ring,he]
    push_cast at ih ⊢
    rw [ih]
    ring
  | pred n ih =>
    have hh := he (z+((-↑n-1:ℤ):ℂ)*M)
    rw [show z+((-↑n-1:ℤ):ℂ)*M+M = z+((-↑n:ℤ):ℂ)*M by push_cast;ring,ih] at hh
    push_cast at hh ⊢
    linear_combination -hh

theorem deck_shift (h : Deck F M L) (k : ℤ × ℤ) (z : ℂ) :
    F (z+shift M k) = F z + shift L k := by
  rw [shift,shift,← add_assoc,translate_int h.along,translate_int h.across,add_assoc]

/-- A rectangle works even when the real period is sheared. -/
def tile (M : ℂ) : Set ℂ := {z | z.re ∈ Ico 0 M.re ∧ z.im ∈ Ico 0 (2*Real.pi)}

theorem measurable_tile (M : ℂ) : MeasurableSet (tile M) :=
  (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

theorem volume_tile (M : ℂ) : volume (tile M) = ENNReal.ofReal (2*Real.pi*M.re) := by
  let R := Ico 0 M.re ×ˢ Ico 0 (2*Real.pi)
  have hr : MeasurableSet R := measurableSet_Ico.prod measurableSet_Ico
  change volume (Complex.measurableEquivRealProd ⁻¹' R) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hr.nullMeasurableSet]
  change (volume.prod volume) R = _
  rw [Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,sub_zero,sub_zero,mul_comm,
    ENNReal.ofReal_mul (show 0 ≤ 2*Real.pi by positivity)]

end LeanLibrary.PeriodTiles

module

public import LeanLibrary.ComplexDynamics.StandardTraceSpeeds.Scale

/-! StandardTraceSpeeds — Path. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StandardTraceSpeeds

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.CanonicalRays LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets
open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
open LeanLibrary.ModelLayers LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion
open LeanLibrary.PeriodTiles LeanLibrary.ModelSquareSum
variable {k m l : ℕ} {s X : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}
variable {x y w : ℂ}

/-- s=0 is the middle ray, s=±1 the two sloping sides. -/
def path (s X : ℝ) : ℂ := ↑(level X) * (1 + s*I) + I/2

def trace (D : ℂ → ℂ) (s : ℝ) := D ∘ path s

theorem on_layer (hs : |s| ≤ 1) (hx : X ∈ Icc (k:ℝ) (k+1)) :
    path s X ∈ layer (k+1) := by
  have ha := level_anti hx.2
  have hb := level_anti hx.1
  have hc : level X ≤ 1/16 := hb.trans (upper k)
  have hh := abs_le.mp (show |level X*s| ≤ level X by
    rw [abs_mul,abs_of_pos (level_pos _)]
    exact mul_le_of_le_one_right (level_pos _).le hs)
  simp only [layer,mem_ofPred_eq,path,Nat.cast_succ,add_re,add_im,mul_re,mul_im,
    ofReal_re,ofReal_im,one_re,one_im,I_re,I_im]
  norm_num
  rw [← level_step]
  exact ⟨ha,hb,by linarith [hh.1],by linarith [hh.2],by rw [← abs_mul];exact abs_le.mpr hh⟩

def velocity (s X : ℝ) : ℂ := ↑(-level X * Real.log 2) * (1+s*I)

theorem speed (s X : ℝ) : HasDerivAt (path s) (velocity s X) X := by
  have hh : HasDerivAt level (-level X * Real.log 2) X := by
    have hg := ((((hasDerivAt_id' X).mul_const (Real.log 2)).neg).exp).div_const 16
    convert hg using 1
    · rfl
    · simp [level];ring
  exact (hh.ofReal_comp.mul_const _).add_const _

theorem velocity_bound (hs : |s| ≤ 1) (X : ℝ) : ‖velocity s X‖ ≤ 2*level X := by
  have hl := level_pos X
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ht := norm_add_le (1:ℂ) (s*I)
  rw [norm_one,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [velocity,norm_mul,Complex.norm_real,norm_mul,norm_neg,Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg hp.le,mul_comm (2:ℝ)]
  exact mul_le_mul (mul_le_of_le_one_right hl.le (by linarith)) (by linarith)
    (norm_nonneg _) hl.le

end LeanLibrary.StandardTraceSpeeds

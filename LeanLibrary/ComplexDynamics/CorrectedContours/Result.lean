module

public import LeanLibrary.ComplexDynamics.CorrectedContours.Segments

/-! CorrectedContours — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CorrectedContours

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
variable {a b d l x y R : ℝ} {D F : ℂ → ℂ} {g : ℝ → ℝ} {v u : ℂ} {γ : ℝ → ℂ}

open LeanLibrary.SheetRayFormula LeanLibrary.PolygonTruncation

def atEnd (F D : ℂ → ℂ) (v w : ℂ) := F (D w)*(D w-v)

theorem side_formula (F D : ℂ → ℂ) (v : ℂ) (d l a b : ℝ) :
    side F D v d l a b = along (pull F D) d l a b -
      atEnd F D v (bottom d l b) + atEnd F D v (bottom d l a) := by
  simp only [side,segment,corrected,comp_apply,along,pull,atEnd,mul_assoc]

theorem cross_formula (F D : ℂ → ℂ) (v : ℂ) (x a b : ℝ) :
    cross F D v x a b = across (pull F D) x a b -
      atEnd F D v (column x b) + atEnd F D v (column x a) := by
  simp only [cross,segment,corrected,comp_apply,across,pull,atEnd,column,mul_assoc]

def slopes (F D : ℂ → ℂ) (v : ℂ) (d l a b : ℝ) :=
  side F D v d l a b - side F D v (-d) (1-l) a b

theorem contour (F D : ℂ → ℂ) (v : ℂ) (d l a b : ℝ) :
    boundary (pull F D) d l a b = slopes F D v d l a b +
      (cross F D v b (low d l b) (high d l b) - cross F D v a (low d l a) (high d l a)) := by
  have he (x : ℝ) : column x (high d l x) = bottom (-d) (1-l) x := TrapezoidGreen.reverse d l x
  have he' (x : ℝ) : column x (low d l x) = bottom d l x := rfl
  simp only [boundary,slopes,side_formula,cross_formula,he,he']
  abel

theorem cross_split (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (v : ℂ) (hx : 0 < x) (hb : 0 < a) (hc : b < 1) (hy : y ∈ Icc a b) :
    cross F D v x a y + cross F D v x y b = cross F D v x a b :=
  split_at ha hf (cross_speed x) (fun _ hw =>
    ⟨hx,hb.trans_le hw.1,hw.2.trans_lt hc⟩) v hy

def fixed (F D : ℂ → ℂ) (v : ℂ) :=
  cross F D v (1/8) (1/8) (7/8) - cross F D v (1/16) (1/16) (7/16)
    - cross F D v (1/16) (9/16) (15/16)

def moving (F D : ℂ → ℂ) (v : ℂ) (n : ℕ) :=
  cross F D v (level n) (1/2-level n) (1/2+level n)

def sidesAt (F D : ℂ → ℂ) (v : ℂ) (n : ℕ) :=
  slopes F D v 1 0 (1/16) (1/8) + slopes F D v (-1) (1/2) (level n) (1/16)

theorem outline_eq (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F) (v : ℂ) (n : ℕ) :
    outline (pull F D) n = sidesAt F D v n + fixed F D v - moving F D v n := by
  have h₁ := cross_split (x:=1/16) (a:=1/16) (b:=15/16) (y:=7/16)
    ha hf v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := cross_split (x:=1/16) (a:=7/16) (b:=15/16) (y:=9/16)
    ha hf v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [outline,contour F D v,contour F D v,sidesAt,fixed,moving]
  rw [show high (-1) (1/2) (level n) = 1/2+level n by unfold high low;ring,
    show low (-1) (1/2) (level n) = 1/2-level n by unfold low;ring]
  norm_num [high,low] at h₁ h₂ ⊢
  rw [← h₁,← h₂]
  abel

end LeanLibrary.CorrectedContours

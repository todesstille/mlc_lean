module

public import LeanLibrary.ComplexDynamics.ModelCollar.Bounds

public import Mathlib.Analysis.Real.Pi.Bounds

/-! Signed height and the inverse branches represented in the collar. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelCollar

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

open scoped Real

theorem scale (hs : Sign s) (w : ℂ) :
    ‖mark s w ^ 2‖ = 4/27 * Real.exp (-(2*π)*(s.re*w.im)) := by
  have hn : ‖s‖ = 1 := by rcases hs with rfl|rfl <;> simp
  rw [norm_pow,mark,norm_mul,norm_mul,norm_mul,norm_neg,hn,norm_I,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),norm_exp,(phase_parts hs w).1,one_mul,one_mul,
    mul_pow,Real.sq_sqrt (by norm_num),sq,← Real.exp_add]
  congr 2;ring

theorem exp_lower {x : ℝ} (h : 13 ≤ x) : 10^22 ≤ Real.exp (2*π*x) := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^78 := by norm_num
    _ ≤ Real.exp 1 ^ 78 := by gcongr
    _ = Real.exp ((78:ℕ)* (1:ℝ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num;nlinarith [Real.pi_gt_three])

theorem scale_low (hs : Sign s) (h : s.re*w.im ≤ -13) :
    10^20 < ‖mark s w ^ 2‖ := by
  rw [scale hs,neg_mul,← mul_neg]
  linarith [exp_lower (show 13 ≤ -(s.re*w.im) by linarith)]

theorem scale_high (hs : Sign s) (h : 13 ≤ s.re*w.im) :
    ‖mark s w ^ 2‖ < 1/10^14 := by
  rw [scale hs,neg_mul,Real.exp_neg,← one_div]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^22) (exp_lower h)]

theorem small_value (hs : Sign s) (hu : u ∈ half) (i : Label)
    (ht : ‖value s i u‖ ≤ 1/4) : i = .a := by
  let v := pick s i u
  have hv : v.re^2+v.im^2 ≤ 1/4 := by
    rwa [value,norm_pow,norm2] at ht
  have he : cover v = u := pick_cover hs i hu
  have hp : v ∈ closedRegion := by
    have hc : 0 ≤ (cover v).re := by rw [he];exact hu
    rw [(cover_parts v).1] at hc
    exact ⟨nonneg_of_mul_nonneg_left hc (by nlinarith),by nlinarith⟩
  have h := (principal_unique hp he).symm
  have hn : 1+3*v^2 ≠ 0 := by
    intro he'
    have hh := congrArg Complex.re he'
    norm_num [pow_two,mul_re,mul_im] at hh
    nlinarith
  rw [h] at hn
  cases i with
  | a => rfl
  | b => exact False.elim (hn (((other_fixed (flip hs) (principal_spec hu).1).mp h).1))
  | c => exact False.elim (hn (((other_fixed hs (principal_spec hu).1).mp h).1))

theorem in_range (hs : Sign s) (hw : w ∈ CubicLog.strip) (i : Label)
    (ht : panel s i w ∈ collar) :
    -13 < s.re*w.im ∧ (s.re*w.im < 13 ∨ i = .a) := by
  obtain ⟨hl,hu⟩ := model_bounds ht
  rw [panel_model hs i hw] at hl hu
  constructor
  · exact lt_of_not_ge (fun h => (scale_low hs h).not_ge hl)
  · by_cases h : s.re*w.im < 13
    · exact Or.inl h
    · exact Or.inr (small_value hs (mark_mem hs hw) i
        (le_of_not_ge (fun ht' => (scale_high hs (not_lt.mp h)).not_ge (hu ht'))))

end LeanLibrary.ModelCollar

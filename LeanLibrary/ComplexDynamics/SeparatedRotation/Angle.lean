module

public import LeanLibrary.ComplexDynamics.SeparatedRotation.Test

/-! Separation from the auxiliary disks forces a lower bound on the real part. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeparatedRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

def minor (r : ℝ) := 1.14/r - 0.1*r
def major (r : ℝ) := 1.14/r + 0.1*r

theorem ellipse_parts (ht : t ∈ disk) :
    (J t).re = major ‖t‖ * (t.re / ‖t‖) - 0.18 ∧
    (J t).im = -minor ‖t‖ * (t.im / ‖t‖) ∧
    (t.re / ‖t‖)^2 + (t.im / ‖t‖)^2 = 1 := by
  have hn := norm_ne_zero_iff.mpr ht.1
  obtain ⟨hr,hi⟩ := components t
  rw [eq_sub_iff_add_eq.mpr hr,hi,major,minor,div_pow,div_pow,← add_div,← norm2]
  refine ⟨?_,?_,div_self (pow_ne_zero 2 hn)⟩ <;> field_simp

theorem major_pos (ht : t ∈ disk) : 1.3 ≤ major ‖t‖ ∧ 1.3 ≤ minor ‖t‖ := by
  have he : 1.4 ≤ 1.14 / ‖t‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr ht.1)];linarith [ht.2]
  unfold major minor
  constructor <;> linarith [ht.2,norm_nonneg t]

theorem real_part (ht : t ∈ disk) (hz : -0.18 ≤ (J t).re) : 0 ≤ t.re/‖t‖ := by
  rw [(ellipse_parts ht).1] at hz
  apply nonneg_of_mul_nonneg_right _ (by linarith [(major_pos ht).1] : 0 < major ‖t‖)
  linarith

theorem ellipse_radius (ht : t ∈ disk) (hz : -0.18 ≤ (J t).re) :
    ‖J t‖^2 ≤ (minor ‖t‖)^2 + 0.0324 := by
  obtain ⟨hr,hi,hh⟩ := ellipse_parts ht
  have hd : (major ‖t‖)^2 = (minor ‖t‖)^2 + 0.456 := by
    have hn := norm_ne_zero_iff.mpr ht.1
    unfold major minor;field_simp;ring
  have hs := real_part ht hz
  have hc : t.re / ‖t‖ ≤ 1 := by nlinarith [sq_nonneg (t.im / ‖t‖)]
  have he := mul_le_mul_of_nonneg_right (major_pos ht).1 hs
  rw [norm2,hr,hi,sub_sq,mul_pow,hd,mul_pow,neg_sq]
  linarith [congrArg (fun x => (minor ‖t‖)^2*x) hh,mul_le_mul_of_nonneg_left hc hs]

def ordinate (a : ℝ) := 0.867 * (minor a - 0.9676/minor a)

theorem minor_anti {a : ℝ} (ha : 0 < a) (hh : a ≤ ‖t‖) : minor ‖t‖ ≤ minor a := by
  unfold minor
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.14) ha hh]

theorem height (ht : t ∈ disk) (hz : -0.18 ≤ (J t).re) (hs : separated (J t))
    {a : ℝ} (ha : 0 < a) (hh : a ≤ ‖t‖) : |t.im/‖t‖| ≤ ordinate a := by
  have hp := (major_pos ht).2
  have hm : 0 < minor ‖t‖ := by linarith
  have hl : |(J t).im| ≤ 0.867*(‖J t‖^2-1) := by
    have hu : 0 < ‖J t‖^2-1 := by nlinarith [hs.1]
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 0.867*(‖J t‖^2-1)),sq_abs,mul_pow]
    linarith [hs.2,sq_nonneg (‖J t‖^2-1)]
  rw [(ellipse_parts ht).2.1,abs_mul,abs_neg,abs_of_pos hm] at hl
  have he : |t.im/‖t‖| ≤ 0.867*(minor ‖t‖ - 0.9676/minor ‖t‖) := by
    rw [← mul_le_mul_iff_right₀ hm]
    linarith [ellipse_radius ht hz,mul_div_cancel₀ (0.9676:ℝ) hm.ne']
  have hu := minor_anti ha hh
  unfold ordinate
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.9676) hm hu]

theorem angle (ht : t ∈ disk) (hz : -0.18 ≤ (J t).re) (hs : separated (J t))
    {a c : ℝ} (ha : 0 < a) (hh : a ≤ ‖t‖) (hc : c^2 + (ordinate a)^2 ≤ 1) :
    c * ‖t‖ ≤ t.re := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) (height ht hz hs ha hh) 2
  rw [sq_abs] at hi
  rw [← le_div_iff₀ (norm_pos_iff.mpr ht.1)]
  apply le_of_sq_le_sq _ (real_part ht hz)
  linarith [(ellipse_parts ht).2.2]

end LeanLibrary.SeparatedRotation

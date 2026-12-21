module

public import LeanLibrary.ComplexDynamics.SectorPullback.Region

/-! Uniform first-pullback bounds for all marked models. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorPullback

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem quadratic_small (y : ℂ) : ‖quadratic y‖ ≤ 2*‖y‖ := by
  let s := Complex.sqrt (1 + 27/4*y)
  have he : s^2 = 1+27/4*y := Complex.sq_sqrt _
  have hs : 1 ≤ ‖s+1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re,one_re]; exact le_add_of_nonneg_left (Complex.sqrt_re_nonneg _)
  have hh : quadratic y*(s+1) = 2*y := by
    change 8/27*(s-1)*(s+1) = 2*y
    rw [mul_assoc,mul_comm (s-1),← sq_sub_sq,he];ring
  have hn := congrArg norm hh
  rw [norm_mul,norm_mul,norm_ofNat] at hn
  rw [← hn]
  exact le_mul_of_one_le_right (norm_nonneg _) hs

theorem quad_safe (hy : sectorImage y) : safe (-4/quadratic y) := by
  let z := -4/quadratic y
  have hn : quadratic y ≠ 0 := by
    intro he
    apply hy.small.1
    rw [← quadratic_right y,he];norm_num [Qzero]
  have hl : 11.6 < ‖z‖ := by
    rw [show z = _ from rfl,norm_div,norm_neg,norm_ofNat,lt_div_iff₀ (norm_pos_iff.mpr hn)]
    linarith [quadratic_small y,hy.small.2]
  have he : F Qzero z = -4/y := by
    rw [F,show z = _ from rfl,div_div_cancel₀ (by norm_num : (-4:ℂ) ≠ 0),quadratic_right]
  have hh : F Qzero z ∈ sector := he.symm ▸ (show -4/y ∈ sector from hy)
  refine ⟨by linarith,?_⟩
  change 0 < z.re ∨ 8 < |z.im|
  by_contra! h
  have hd : 11.6 < ‖z-6.75‖ := by
    rw [← sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 11.6) (norm_nonneg _),norm2]
    norm_num
    have hc := pow_lt_pow_left₀ hl (by norm_num) (by decide : (2:ℕ) ≠ 0)
    nlinarith [norm2 z,h.1]
  have hp : ‖45.5625/(z-6.75)‖ ≤ 4 := by
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖z-6.75‖)]
    norm_num;linarith
  rw [quad_eq (by linarith : 6.75 < ‖z‖)] at hh
  have hr := right_sector hh
  rw [quad,add_re,add_re,add_im,add_im,show (6.75:ℂ).im = 0 by norm_num,
    show (6.75:ℂ).re = 6.75 by norm_num,add_zero] at hr
  linarith [abs_add_le z.im (45.5625/(z-6.75)).im,(abs_im_le_norm _).trans hp,
    (Complex.re_le_norm _).trans hp]

theorem cubic_safe (hφ : IsNormalizer φ) (hy : sectorImage y) :
    safe (-4/φ (cubic y)) := by
  obtain ⟨t,ht,hn,he,hq⟩ := principal_label hy
  rw [← he]
  exact image_safe hφ ht (by rw [hq];exact hy) hn

/-- The selected physical inverse and the exclusion needed to take its
two further lifts are valid even at the critical value. -/
structure First (f : ℂ → ℂ) (S : Set ℂ) (G : ℂ → ℂ) : Prop extends Principal f S G where
  region : ∀ y, sectorImage y → safe (-4/G y)

theorem first_exists (hf : Based f S) : ∃ G, First f S G := by
  rcases hf with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · exact ⟨quadratic,principal_quadratic,fun _ hy => quad_safe hy⟩
  · exact ⟨φ ∘ cubic,principal_cubic hφ,fun _ hy => cubic_safe hφ.normal hy⟩

theorem First.lift {G : ℂ → ℂ} (h : First f S G) (hy : sectorImage y) :
    G y ∈ S ∧ f (G y) = y ∧ safe (-4/G y) := by
  refine ⟨?_,?_,h.region y hy⟩
  · by_cases hn : y = criticalValue
    · rw [hn];exact h.point
    exact h.maps (hy.window hn)
  · by_cases hn : y = criticalValue
    · rw [hn];exact h.value
    exact h.right y (hy.window hn)

end LeanLibrary.SectorPullback

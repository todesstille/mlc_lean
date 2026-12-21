module

public import LeanLibrary.ComplexDynamics.SheetSign.Path

/-! The cubic step preserves the sign of the sheet on the safe region. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetSign

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

private theorem link {a b c : ℝ} (h : 0 < a*b) (k : 0 < b*c) : 0 < a*c := by
  apply pos_of_mul_pos_right _ (sq_nonneg b)
  rw [show b^2 * (a*c) = (a*b)*(b*c) by ring]
  exact mul_pos h k

private theorem transfer {a b c d : ℝ} (h : 0 < a*b) (he : a = c*d) (hd : 0 ≤ d) :
    0 < c*b := by
  rw [he,mul_right_comm] at h
  exact pos_of_mul_pos_left h hd

theorem pre_sign (hu : u ∈ X) (hn : u.im ≠ 0) : 0 < (RepellingSheet.pre u).im * u.im := by
  have hm := on_base hu
  obtain ⟨hl,_⟩ := solves hm
  have hp := sub_pos.mpr hl.2
  have he := sign_im hm
  have hh : (solve u).im ≠ 0 := left_ne_zero_of_mul (he ▸ hn :
    (solve u).im * (1+3*(solve u).re^2-(solve u).im^2) ≠ 0)
  rw [he,RepellingSheet.pre,sq,mul_im]
  have hs := mul_pos (mul_pos hl.1 (sq_pos_of_ne_zero hh)) hp
  linarith

theorem exterior_sign (hu : u ∈ X) (hn : u.im ≠ 0) : 0 < (exterior u).im * u.im := by
  have hm := on_base hu
  have he : (RepellingSheet.pre u).im =
      (RepellingSheet.root u).im * (2*(RepellingSheet.root u).re) := by
    have hh := congrArg Complex.im (RepellingSheet.root_sq u)
    rw [sq,mul_im,add_im,one_im] at hh
    linarith
  have hl := transfer (pre_sign hu hn) he (by linarith [(root_argument hm).1])
  have hs := (exterior_parts hm).2
  linarith [mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr (exterior_ne hm))),
    congrArg (fun x : ℝ => x*u.im) hs]

theorem label_sign (hu : u ∈ X) (hn : u.im ≠ 0) :
    0 < (Complex.sqrt (-label u)).im * u.im := by
  have hm := (label_spec hu).1
  have he := exterior_sign hu hn
  rw [← (label_spec hu).2,(components _).2] at he
  have hl : 0 < (-label u).im * u.im := by
    rw [neg_im]
    apply transfer he rfl
    rw [sub_nonneg,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hm.1))]
    nlinarith [hm.2,norm_nonneg (label u)]
  have hs := congrArg Complex.im (Complex.sq_sqrt (-label u))
  rw [sq,mul_im] at hs
  apply transfer hl (d := 2*(Complex.sqrt (-label u)).re) (by linarith)
  exact mul_nonneg (by norm_num) (Complex.sqrt_re_nonneg _)

theorem step_sign (hφ : IsNormalizer φ) (hu : u ∈ X) (hh : safe (project u)) :
    0 < (step φ u).im * u.im := by
  have hn := imaginary_ne (safe_slit hh)
  have ht := label_spec hu
  have hs : separated (J (label u)) := by
    rw [ht.2];exact ⟨outside (on_base hu),disks (on_base hu)⟩
  have hp : safe (Q (J (label u))) := by
    rw [ht.2,exterior_equation (on_base hu)];exact hh
  have he := link (preserve (normal_schlicht hφ) ht.1 hs hp) (label_sign hu hn)
  rw [step,mul_assoc,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,mul_assoc]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) he

end LeanLibrary.SheetSign

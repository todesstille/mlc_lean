module

public import LeanLibrary.ComplexDynamics.PullbackPair.Roots

/-! An exterior label for the two marked cubic roots on the whole closed middle block. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PullbackPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem patch_ne (hv : v ∈ patch) : v ≠ 0 := by
  intro he;have hh := hv.1;simp [he] at hh

theorem square_model (v : ℂ) : model (v^2) = cover v ^ 2 := by unfold model cover;ring

theorem patch_slit (hv : v ∈ patch) : 1+v^2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  norm_num [sq,mul_re,mul_im]
  by_cases hh : v.re = 0
  · have hl := patch_bound hv
    rw [hh] at hl ⊢
    left; nlinarith
  · right
    have hm := mul_ne_zero hh hv.1.ne'
    intro ht
    apply hm;linarith

theorem patch_angle (hv : v ∈ patch) : -‖1+v^2‖ < 2*(1+v^2).re := by
  rcases lt_trichotomy 0 v.re with h|h|h
  · exact RepellingSheet.angle ⟨h,patch_bound hv⟩
  · have hh := patch_bound hv
    have hp : 0 < (1+v^2).re := by
      rw [← h] at hh
      rw [add_re,one_re,sq,mul_re,← h];nlinarith
    linarith [norm_nonneg (1+v^2)]
  have he : -v ∈ chamber := by
    refine ⟨by rw [neg_re];linarith,?_⟩
    rw [neg_re,neg_im,neg_sq,neg_sq]
    exact patch_bound hv
  simpa only [neg_sq] using RepellingSheet.angle he

theorem exterior_label (hv : v ∈ patch) : ∃ z, separated z ∧ L z = v^2 := by
  let s := Complex.sqrt (1+v^2)
  have he : s^2 = 1+v^2 := Complex.sq_sqrt _
  have hs : 0 < s.re := (Complex.sqrt_re_pos_iff _).mpr (patch_slit hv)
  have ht := patch_angle hv
  rw [← he,norm_pow,norm2,sq s,mul_re] at ht
  have hd : 1-s ≠ 0 := by
    intro hh
    rw [← sub_eq_zero.mp hh,one_pow] at he
    exact (pow_ne_zero 2 (patch_ne hv)) (add_eq_left.mp he.symm)
  let z := (1+s)/(1-s)
  have ha : 1+z = 2/(1-s) := by unfold z;field_simp;ring
  have hz : 1 < ‖z‖ := by
    rw [show z = _ from rfl,norm_div,lt_div_iff₀ (norm_pos_iff.mpr hd),one_mul,
      add_comm 1,norm_sub_rev,← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm2_sub,norm2_add]
    linarith
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · have hn : 1+z ≠ 0 := by rw [ha];exact div_ne_zero (by norm_num) hd
    have hk : s*(1+z) = z-1 := by rw [ha];unfold z;field_simp;ring
    have hp := congrArg (fun w => w * conj (1+z)) hk
    simp only [mul_assoc,mul_conj] at hp
    have hr := congrArg Complex.re hp
    have hi := congrArg Complex.im hp
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,sub_re,sub_im,one_re,one_im,conj_re,
      conj_im,add_re,add_im] at hr hi
    have hh := mul_lt_mul_of_pos_right (show s.im^2 < 3*s.re^2 by linarith)
      (sq_pos_of_pos (normSq_pos.mpr hn))
    have hr' : s.re * normSq (1+z) = ‖z‖^2-1 := by rw [norm2];linarith
    have hi' : s.im * normSq (1+z) = 2*z.im := by linarith
    rw [mul_assoc 3,← mul_pow,← mul_pow,hr',hi'] at hh
    linarith
  · rw [L,ha];unfold z;field_simp;linear_combination 4*he

end LeanLibrary.PullbackPair

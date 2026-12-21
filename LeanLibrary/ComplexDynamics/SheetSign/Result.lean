module

public import LeanLibrary.ComplexDynamics.SheetSign.Cubic

/-! The two possible continuations are distinguished by sign on the safe region. -/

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

theorem signed_sign (hu : u ∈ X) (hn : u.im ≠ 0) : 0 < (signedRoot u).im * u.im := by
  have he := congrArg Complex.im (signedRoot_sq hu)
  norm_num [sq,mul_re,mul_im] at he
  have hp := congrArg (fun x : ℝ => x*u.im) he
  have hh : (signedRoot u).re * ((signedRoot u).im*u.im) = 27/4*u.re*u.im^2 := by
    linarith
  rcases lt_trichotomy 0 u.re with h|h|h
  · apply pos_of_mul_pos_right _ (signed_positive hu h).le
    rw [hh]
    exact mul_pos (mul_pos (by norm_num) h) (sq_pos_of_ne_zero hn)
  · have hs := (Complex.sqrt_re_pos_iff _).mpr (factor_slit hu)
    rw [signedRoot,mul_im,← h,zero_mul,zero_add,mul_right_comm]
    exact mul_pos (mul_self_pos.mpr hn) hs
  · have hv : -u ∈ X := by
      have he : project (-u) = project u := by rw [project,neg_sq,project]
      rw [X,mem_ofPred,he]
      exact ⟨neg_ne_zero.mpr hu.1,hu.2.1,hu.2.2.1,Or.inl (by rw [neg_re];linarith)⟩
    have hs := signed_positive hv (by rw [neg_re];linarith)
    have he' : signedRoot (-u) = -signedRoot u := by
      rw [signedRoot,signedRoot,factor,factor,project,project,neg_sq,neg_mul]
    rw [he',neg_re] at hs
    apply pos_of_mul_pos_right _ hs.le
    rw [neg_mul,hh]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h)
      (sq_pos_of_ne_zero hn))

theorem quadratic_sign (hu : u ∈ X) (hn : u.im ≠ 0) : 0 < (stepQ u).im * u.im := by
  have he := congrArg Complex.im (show stepQ u ^ 2 = preQ u from Complex.sq_sqrt _)
  rw [sq,mul_im,preQ,mul_im,sub_im,one_im] at he
  norm_num at he
  apply pos_of_mul_pos_right _ (stepQ_pos hu).le
  linarith [congrArg (fun x : ℝ => x*u.im) he,signed_sign hu hn]

theorem branch_sign (hg : Branch f S g) (hu : u ∈ X) (hh : safe (project u)) :
    0 < (g u).im * u.im := by
  rcases hg.chosen with ⟨_,rfl⟩|⟨φ,hφ,rfl⟩
  · exact quadratic_sign hu (imaginary_ne (safe_slit hh))
  exact step_sign hφ.normal hu hh

theorem upper_step (hg : Branch f S g) (hu : u ∈ X) (hh : safe (project u)) (hi : 0 < u.im) :
    CriticalPair.up (g u ^ 2) = g u :=
  up_eq (branch_pulled hg hu hh).negative (pos_of_mul_pos_left (branch_sign hg hu hh) hi.le) rfl

theorem lower_step (hg : Branch f S g) (hu : u ∈ X) (hh : safe (project u)) (hi : u.im < 0) :
    CriticalPair.up (g u ^ 2) = -g u := by
  apply up_eq (branch_pulled hg hu hh).negative _ (neg_sq _)
  rw [neg_im]
  apply pos_of_mul_pos_left _ (neg_pos.mpr hi).le
  rw [neg_mul_neg];exact branch_sign hg hu hh

end LeanLibrary.SheetSign

module

public import LeanLibrary.ComplexDynamics.SlidingCuts.Sheet

/-! SlidingCuts — Ends. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlidingCuts

open Complex Function Set Filter Metric Topology
open LeanLibrary.SquareLogarithm LeanLibrary.RayComplement LeanLibrary.RayReciprocity

local notation "J" => unitInterval
variable {P A L : J → ℂ} {H : J × J → ℂ} {x : ℂ}

theorem left_end (hc : Continuous P) (h : ∀ t, x.re < (P t).re) :
    actual P x = straight P x := by
  have hp (t) : 0 < (P t-x).re := by rw [sub_re]; exact sub_pos.mpr (h t)
  have hn (t) : P t-x ≠ 0 := by
    intro he; simpa [he] using hp t
  have hl : PathLog (fun t => (P t-x)/(P 0-x))
      (fun t => Complex.log (P t-x) - Complex.log (P 0-x)) := by
    refine ⟨((hc.sub continuous_const).clog (fun t => Or.inl (hp t))).sub continuous_const,
      sub_self _,?_⟩
    intro t; rw [Complex.exp_sub,Complex.exp_log (hn _),Complex.exp_log (hn _)]
  exact congrFun (path_branch_eq hl) 1

theorem right_end (hc : Continuous P) (hs : Sides P)
    (hx : x.im = 0) (h : ∀ t, (P t).re < x.re) :
    actual P x ≠ straight P x := by
  have hp (t) : 0 < (x-P t).re := by rw [sub_re]; exact sub_pos.mpr (h t)
  have hn (t) : x-P t ≠ 0 := by
    intro he; simpa [he] using hp t
  have hl : PathLog (fun t => (P t-x)/(P 0-x))
      (fun t => Complex.log (x-P t) - Complex.log (x-P 0)) := by
    refine ⟨((continuous_const.sub hc).clog (fun t => Or.inl (hp t))).sub continuous_const,
      sub_self _,?_⟩
    intro t
    rw [Complex.exp_sub,Complex.exp_log (hn _),Complex.exp_log (hn _),← neg_sub (P t) x,
      ← neg_sub (P 0) x,neg_div_neg_eq]
  have hv : actual P x = Complex.log (x-P 1) - Complex.log (x-P 0) :=
    congrFun (path_branch_eq hl) 1
  have h₀ : (P 0-x).arg < 0 := arg_neg_iff.mpr (by rw [sub_im,hx,sub_zero]; exact hs.low)
  have h₁ : 0 ≤ (P 1-x).arg :=
    not_lt.mp (arg_neg_iff.not.mpr (by rw [sub_im,hx,sub_zero]; exact hs.high.not_gt))
  have g₁ : (x-P 1).arg < 0 := arg_neg_iff.mpr (by rw [sub_im,hx]; exact sub_neg.mpr hs.high)
  have g₀ : 0 ≤ (x-P 0).arg :=
    not_lt.mp (arg_neg_iff.not.mpr (by rw [sub_im,hx]; exact (sub_pos.mpr hs.low).not_gt))
  rw [hv,straight]
  intro he
  have hi := congrArg Complex.im he
  rw [sub_im,sub_im,log_im,log_im,log_im,log_im] at hi
  linarith

end LeanLibrary.SlidingCuts

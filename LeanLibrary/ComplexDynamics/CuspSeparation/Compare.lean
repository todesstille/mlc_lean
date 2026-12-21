module

public import LeanLibrary.ComplexDynamics.CuspSeparation.Charts

/-! CuspSeparation — Compare. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspSeparation

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.CuspInterior
variable {z w u v : ℂ} {r B : ℝ} {S : Set ℂ} {n : ℕ}

def reciprocal (z : ℂ) := Complex.exp (-z)

theorem disk (hz : 0 ≤ z.re) : ‖reciprocal z‖ ≤ 1 := by
  rwa [reciprocal,Complex.norm_exp,Real.exp_le_one_iff,neg_re,neg_nonpos]

theorem smaller (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hn : z ≠ w) :
    ‖corr (reciprocal z)-corr (reciprocal w)‖ < ‖z-w‖ := by
  by_cases hh : reciprocal z = reciprocal w
  · rw [hh,sub_self,norm_zero]
    exact norm_sub_pos_iff.mpr hn
  apply (strict (disk hz) (disk hw) hh).trans_le
  simpa only [reciprocal,show -z- -w = w-z by abel,norm_sub_rev w z] using
    distance (neg_re z ▸ neg_nonpos.mpr hz : (-z).re ≤ 0)
      (neg_re w ▸ neg_nonpos.mpr hw : (-w).re ≤ 0)

def changeLog (z : ℂ) := z + corr (reciprocal z)

theorem change_cont (hz : 0 ≤ z.re) : ContinuousAt changeLog z :=
  continuousAt_id.add ((corr_cont (disk hz)).comp (f := reciprocal) (by unfold reciprocal;fun_prop))

theorem reduces (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hn : z ≠ w) :
    ‖changeLog z-changeLog w‖ < 2 * ‖z-w‖ := by
  rw [changeLog,changeLog,add_sub_add_comm]
  linarith [smaller hz hw hn,norm_add_le (z-w) (corr (reciprocal z)-corr (reciprocal w))]

theorem doubled (hz : 0 ≤ z.re) (he : Complex.exp z = 2*quadraticMap (1/4) w) :
    Complex.exp (changeLog z) = (2*w)^2 := by
  rw [changeLog,Complex.exp_add,corr,Complex.exp_log (slitPlane_ne_zero (slit (disk hz))),
    reciprocal,Complex.exp_neg,mul_sub,mul_inv_cancel₀ (Complex.exp_ne_zero z),he]
  unfold quadraticMap
  ring

variable {F L G M : ℂ → ℂ}

theorem compare (hs : IsPreconnected S) (hl : Chart S F L B) (hm : Chart S G M B)
    (he : ∀ t ∈ S, G t = quadraticMap (1/4) (F t)) (hz : z ∈ S) (hw : w ∈ S) :
    2 * ‖L z-L w‖ = ‖changeLog (M z)-changeLog (M w)‖ := by
  have hh : ContinuousOn (fun t => changeLog (M t)) S := fun t ht =>
    (change_cont (hm.half t ht)).comp_continuousWithinAt (hm.cont t ht)
  have he' (t) (ht : t ∈ S) : Complex.exp (2*L t) = Complex.exp (changeLog (M t)) := by
    rw [doubled (w := F t) (hm.half t ht) (by rw [hm.value t ht,he t ht]),
        ← hl.value t ht,two_mul,Complex.exp_add,pow_two]
  have h := logarithms hs (continuousOn_const.mul hl.cont) hh he' hz hw
  rw [← h,Pi.mul_apply,Pi.mul_apply,← mul_sub,norm_mul]
  simp

end LeanLibrary.CuspSeparation

module

public import LeanLibrary.ComplexDynamics.RegularOrbit.Result

/-! Separation and sheet recognition along a finite marked itinerary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizedTransit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- Distances here are in the original dynamical plane. -/
def allowance : ℝ := rad/4

theorem allowance_pos : 0 < allowance := div_pos rad_pos (by norm_num)

theorem rotated (hx : Safe f x) (hb : ‖b-1‖ < allowance) (hu : ‖u-x‖ < allowance) :
    b*u ∈ ball x rad := by
  have hh : ‖u‖ ≤ 1 := by
    unfold allowance rad at hu
    linarith [hx.small,norm_le_norm_sub_add u x]
  rw [mem_ball,dist_eq_norm,show b*u-x = (b-1)*u+(u-x) by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  unfold allowance at hb hu
  linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (b-1)),rad_pos]

theorem local_separation (hf : f ∈ baseClass) (hx : Safe f x) (hb : ‖b-1‖ < allowance)
    (hu : ‖u-x‖ < allowance) (hv : ‖v-x‖ < allowance) :
    ‖u-v‖ ≤ 50*‖twist f b u - twist f b v‖ := by
  have ht := hx.separation hf (rotated hx hb hu) (rotated hx hb hv)
  rw [← mul_sub,norm_mul] at ht
  have hn := norm_half (b := b) (hb.trans (by unfold allowance; linarith [rad_pos]))
  unfold twist
  linarith [mul_le_mul_of_nonneg_right hn.le (norm_nonneg (u-v))]

/-- Comparison up to, but excluding, the terminal point. -/
def Follows (f Z : ℂ → ℂ) (b : ℂ) (n : ℕ) (w u : ℂ) :=
  ∀ i < n, ‖(twist f b)^[i] u - Z (w+i)‖ < allowance

theorem follows (hh : Tracks f Z b ε n w u) (he : ε ≤ allowance) :
    Follows f Z b n w u := fun i hi => (hh i hi.le).trans_le he

theorem follows_shift (hh : Tracks f Z b ε n w u) (he : ε ≤ allowance) :
    Follows f Z b n (w+1) (twist f b u) := by
  intro i hi
  have ht := hh (i+1) hi
  rw [iterate_succ_apply,show w+((i+1:ℕ):ℂ) = w+1+i by push_cast;ring] at ht
  exact ht.trans_le he

theorem trace_bound (hf : f ∈ baseClass) (h : Reference f Z) (hb : ‖b-1‖ < allowance)
    (hw : w ∈ target) (hu : Follows f Z b n w u) (hv : Follows f Z b n w v) :
    ‖u-v‖ ≤ 50^n * ‖(twist f b)^[n] u - (twist f b)^[n] v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := local_separation hf (h.safe _ (nat_target hw n)) hb
      (hu n (Nat.lt_succ_self _)) (hv n (Nat.lt_succ_self _))
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ,mul_assoc]
    exact (ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))
      (fun i hi => hv i (Nat.lt_succ_of_lt hi))).trans
        (mul_le_mul_of_nonneg_left hl (by positivity))

theorem recognize (hf : f ∈ baseClass) (h : Reference f Z) (hb : ‖b-1‖ < allowance)
    (hw : w ∈ target) (hu : Follows f Z b n w u) (hv : Follows f Z b n w v)
    (he : (twist f b)^[n] u = (twist f b)^[n] v) : u = v := by
  have ht := trace_bound hf h hb hw hu hv
  rw [he,sub_self,norm_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)

end LeanLibrary.NormalizedTransit

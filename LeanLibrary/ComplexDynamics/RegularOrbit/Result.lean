module

public import LeanLibrary.ComplexDynamics.RegularOrbit.Moving

/-! Finite pullback with uniform tracking of every intermediate point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RegularOrbit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z : ℂ → ℂ} {z w a t : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {S : Set ℂ} {b : ℂ} {U V : ℂ → ℂ}

structure Reference (f Z : ℂ → ℂ)  : Prop extends Parametrization f Z where
  safe : ∀ w ∈ target, Safe f (Z w)

theorem reference_exists (hf : f ∈ baseClass) : ∃ Z, Reference f Z := by
  obtain ⟨g,j,hg,hj,_,hs⟩ := parabolic_strip hf
  exact ⟨physical j,hs,fun _ hw => physical_safe hf hg hj hw⟩

theorem nat_target (hw : w ∈ target) (i : ℕ) : w+i ∈ target := by
  change 1 ≤ w.re at hw
  change 1 ≤ (w+i).re
  rw [add_re,natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem Reference.iterate (h : Reference f Z) (hw : w ∈ target) (i : ℕ) :
    f^[i] (Z w) = Z (w+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply',ih,h.add _ (nat_target hw i),Nat.cast_succ,add_assoc]

/-- Every point of the actual orbit stays near the matching point of the
reference orbit. This records the sheet that was selected by pullback. -/
def Tracks (f Z : ℂ → ℂ) (b : ℂ) (ε : ℝ) (n : ℕ) (w u : ℂ) : Prop :=
  ∀ i ≤ n, ‖(twist f b)^[i] u - Z (w+i)‖ < ε

def budget (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | i+1 => budget (scale ε) i

theorem budget_bounds (he : 0 < ε) (n : ℕ) :
    0 < budget ε n ∧ budget ε n ≤ ε := by
  induction n generalizing ε with
  | zero => exact ⟨he, le_rfl⟩
  | succ n ih =>
    obtain ⟨hp,hu⟩ := ih (scale_pos he)
    exact ⟨hp,hu.trans ((min_le_right _ _).trans (by linarith))⟩

theorem pullback (hf : f ∈ baseClass) (h : Reference f Z) (hs : S ⊆ target)
    (he : 0 < ε) (n : ℕ) (hb : ‖b-1‖ < budget ε n) (ha : AnalyticOnNhd ℂ V S)
    (hv : ∀ w ∈ S, ‖V w-Z (w+n)‖ < budget ε n) :
    ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U S ∧ ∀ w ∈ S,
      (twist f b)^[n] (U w) = V w ∧ Tracks f Z b ε n w (U w) := by
  induction n generalizing S ε V with
  | zero =>
    refine ⟨V,ha,fun w hw => ⟨rfl,?_⟩⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact hv w hw
  | succ n ih =>
    let T := {z : ℂ | z-1 ∈ S}
    have ht : T ⊆ target := fun z hz => by simpa using shift_target (hs hz)
    let W := fun z => V (z-1)
    have hw : AnalyticOnNhd ℂ W T := fun _ hz =>
      (ha _ hz).comp (f := fun z : ℂ => z-1) (analyticAt_id.sub analyticAt_const)
    have hv' : ∀ z ∈ T, ‖W z-Z (z+n)‖ < budget (scale ε) n := by
      intro z hz
      have hh := hv (z-1) hz
      rw [show z-1+((n+1:ℕ):ℂ) = z+n by push_cast;ring] at hh
      exact hh
    obtain ⟨F,hF,hg⟩ := ih ht (scale_pos he) hb hw hv'
    let Y := fun w => F (w+1)
    have hm (w) (hw : w ∈ S) : w+1 ∈ T := by simpa [T] using hw
    have hy : AnalyticOnNhd ℂ Y S := fun w hw =>
      (hF _ (hm w hw)).comp (f := fun z : ℂ => z+1) (analyticAt_id.add analyticAt_const)
    have hb' : ‖b-1‖ < scale ε := hb.trans_le (budget_bounds (scale_pos he) n).2
    have hc (w) (hw : w ∈ S) : ‖Y w - f (Z w)‖ < scale ε := by
      rw [h.add _ (hs hw)]
      simpa only [Y,iterate_zero_apply,Nat.cast_zero,add_zero] using
        (hg _ (hm w hw)).2 0 (Nat.zero_le _)
    refine ⟨fun w => back f b (Z w) (Y w),fun w hw =>
      analytic_back hf (h.safe _ (hs hw)) (h.analytic _ (hs hw)).continuousAt hb'
        (hc w hw) (hy w hw),?_⟩
    intro w hw
    obtain ⟨hstep,hclose⟩ := (h.safe _ (hs hw)).back_step hf hb' (hc w hw)
    obtain ⟨hend,hm'⟩ := hg _ (hm w hw)
    constructor
    · rw [iterate_succ_apply,hstep]
      simpa only [Y,W,add_sub_cancel_right] using hend
    · intro i hi
      cases i with
      | zero => simpa using hclose
      | succ i =>
        rw [iterate_succ_apply,hstep,show w+((i+1:ℕ):ℂ) = w+1+i by push_cast;ring]
        exact (hm' i (Nat.le_of_succ_le_succ hi)).trans_le
          ((min_le_right _ _).trans (by linarith))

end LeanLibrary.RegularOrbit

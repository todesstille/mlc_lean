module

public import LeanLibrary.ComplexDynamics.BridgeMotion.Result

public import LeanLibrary.ComplexDynamics.AbelSampling.Result

/-! A bounded analytic function periodic across an overlapping strip is constant. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndSlope

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- The extension is global even if the overlap equation is only known
on the common part of the strip. -/
def reduce (z : ℂ) := z - (⌊z.re⌋:ℂ)

theorem reduce_mem (z : ℂ) : reduce z ∈ strip := by
  rw [reduce,strip,mem_ofPred_eq,sub_re,intCast_re]
  constructor <;> linarith [Int.floor_le z.re,Int.lt_floor_add_one z.re]

def repeats (h : ℂ → ℂ) : Prop := ∀ z ∈ seam, h (z+1) = h z

theorem reduced_eq (hp : repeats h) (hk : z - (k:ℂ) ∈ strip) :
    h (reduce z) = h (z-k) := by
  rw [strip,mem_ofPred_eq,sub_re,intCast_re] at hk
  have hh : -2 < (⌊z.re⌋:ℝ) - (k:ℝ) ∧ (⌊z.re⌋:ℝ) - (k:ℝ) < 2 := by
    constructor <;> linarith [Int.floor_le z.re,Int.lt_floor_add_one z.re]
  have hi : -2 < ⌊z.re⌋ - k ∧ ⌊z.re⌋ - k < 2 := by exact_mod_cast hh
  have ht := reduce_mem z
  rw [strip,mem_ofPred_eq,reduce,sub_re,intCast_re] at ht
  rcases (show ⌊z.re⌋ = k ∨ ⌊z.re⌋ = k+1 ∨ ⌊z.re⌋ = k-1 by omega) with he|he|he
  · rw [reduce,he]
  · have hs : reduce z ∈ seam := by
      rw [seam,mem_ofPred_eq,reduce,sub_re,intCast_re,he,Int.cast_add,Int.cast_one,abs_lt]
      rw [he,Int.cast_add,Int.cast_one] at ht
      constructor <;> linarith
    have hu := hp _ hs
    rw [show reduce z + 1 = z - k by rw [reduce,he,Int.cast_add,Int.cast_one];ring] at hu
    exact hu.symm
  · have hs : z-k ∈ seam := by
      rw [seam,mem_ofPred_eq,sub_re,intCast_re,abs_lt]
      rw [he,Int.cast_sub,Int.cast_one] at ht
      constructor <;> linarith
    rw [show reduce z = z - k + 1 by rw [reduce,he,Int.cast_sub,Int.cast_one];ring]
    exact hp _ hs

theorem periodic_const (ha : AnalyticOnNhd ℂ h strip) (hp : repeats h)
    (hb : ∀ z ∈ strip, ‖h z‖ ≤ R) (hz : z ∈ strip) (hw : w ∈ strip) : h z = h w := by
  let F := h ∘ reduce
  have hc : Differentiable ℂ F := by
    intro v
    let k := ⌊v.re⌋
    have hm : v-k ∈ strip := reduce_mem v
    have ht : AnalyticAt ℂ (fun u : ℂ => u-k) v := analyticAt_id.sub analyticAt_const
    apply ((ha _ hm).comp (f := fun u : ℂ => u-k) ht).differentiableAt.congr_of_eventuallyEq
    filter_upwards [ht.continuousAt (strip_open.mem_nhds hm)] with _ hu using reduced_eq hp hu
  have hu : Bornology.IsBounded (Set.range F) := by
    apply (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset
    rintro _ ⟨u,rfl⟩
    exact mem_closedBall_zero_iff.mpr (hb _ (reduce_mem u))
  have he {t} (ht : t ∈ strip) : F t = h t := by
    simpa [F] using (reduced_eq (k := 0) hp (z := t) (by simpa using ht))
  rw [← he hz,← he hw,hc.apply_eq_apply_of_bounded hu z w]

end LeanLibrary.EndSlope

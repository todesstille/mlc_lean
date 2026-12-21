module

public import LeanLibrary.ComplexDynamics.LiftDrift.Principal

/-! A bound about one pole, with no upper bound on the height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDrift

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {d : ℝ}

/-- The noncentral poles stay at distance at least one thirty-second
of the period length. -/
def isolated (a w : ℂ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → 1 ≤ 32*‖a‖*‖w-(n:ℂ)/a‖

theorem projection_far (hi : Input h a) (hs : isolated a w) (hf : 1/32 ≤ ‖a‖*‖w‖) :
    ‖tau a (fixedPt h a) w‖ < 4000*‖a‖ := by
  have ha := norm_pos_iff.mpr hi.nonzero
  by_contra! hlarge
  obtain ⟨n,hn⟩ := logarithm_sheet (w := w) hi.nonzero
  have hr : w ∈ regularSet a := by
    change CylinderProjection.factor a w ≠ 1
    intro he
    simp [tau,he] at hlarge
    linarith
  have hd : 0 < 4000*‖a‖ := by positivity
  have hb := large_projection hd hi.upper hr hlarge
  have he := near_period hi.nonzero hd hb (distance_product hn (factor_close hd (by linarith) hb))
  rw [exclusion,lt_div_iff₀ hd] at he
  by_cases hn' : n = 0
  · simp only [hn',Int.cast_zero,zero_div,sub_zero] at he
    linarith
  linarith [hs n hn']

theorem projection_model (hi : Input h a) (hs : isolated a w) (hw : w ≠ 0) :
    ‖tau a (fixedPt h a) w - residue h a / w‖ ≤ 5000*‖a‖ := by
  rcases le_total (‖a‖*‖w‖) (1/32) with hn|hn
  · exact (projection_principal hi hw hn).trans (by linarith [norm_nonneg a])
  have hu : ‖residue h a / w‖ ≤ 640*‖a‖ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hw)]
    linarith [residue_bound hi]
  exact (norm_sub_le _ _).trans (by linarith [projection_far hi hs hn,norm_nonneg a])

theorem projection_model_bound (hi : Input h a) (hs : isolated a w) (hw : w ≠ 0) :
    ‖tau a (fixedPt h a) w‖ ≤ 5000*‖a‖ + 20*‖w‖⁻¹ := by
  have hu : ‖residue h a / w‖ ≤ 20*‖w‖⁻¹ := by
    rw [norm_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (residue_bound hi) (by positivity)
  linarith [projection_model hi hs hw,norm_sub_norm_le (tau a (fixedPt h a) w) (residue h a / w)]

def precision : ℝ := 10^14

theorem projection_narrow (hi : Input h a) (hs : isolated a w)
    (hu : precision*‖a‖ ≤ 1) (hw : precision ≤ ‖w‖) : ‖tau a (fixedPt h a) w‖ ≤ radius/16 := by
  have hp : 0 < precision := by norm_num [precision]
  have hw' := hp.trans_le hw
  have ht := projection_model_bound hi hs (norm_pos_iff.mp hw')
  have hv := one_div_le_one_div_of_le hp hw
  rw [one_div,one_div] at hv
  norm_num [precision,radius] at hu hv ⊢
  linarith

theorem projection_square (hi : Input h a) (hs : isolated a w) (hw : w ≠ 0) :
    ‖tau a (fixedPt h a) w‖^2 ≤ 50000000*‖a‖ + 800*(‖w‖⁻¹)^2 := by
  have ht := projection_model_bound hi hs hw
  have he := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hu : ‖a‖^2 ≤ ‖a‖ := by nlinarith [hi.small,norm_nonneg a]
  nlinarith [sq_nonneg (5000*‖a‖ - 20*‖w‖⁻¹)]

def remainderBound : ℝ := 10^26

theorem single_pole (hi : Input h a) (hs : isolated a w)
    (hu : precision*‖a‖ ≤ 1) (hw : precision ≤ ‖w‖) :
    ‖error (liftMap h a) w - coefficient h a / w‖ ≤
      remainderBound*(‖a‖ + (‖w‖⁻¹)^2) := by
  have hw' := norm_pos_iff.mp ((by norm_num [precision] : 0 < precision).trans_le hw)
  let d := deriv (increment h a) 0
  let v := tau a (fixedPt h a) w
  have ht := increment_remainder hi (projection_narrow hi hs hu hw)
  have hd : ‖d‖ ≤ cauchyBound :=
    derivative_bound (increment_analytic hi) (fun _ hx => increment_bounded hi hx)
      (show (0:ℂ) ∈ LiftBounds.inner from mem_closedBall_self (by norm_num [radius]))
  have he : error (liftMap h a) w - coefficient h a / w =
      (increment h a v - 1 - d*v) + d*(v-residue h a/w) := by
    unfold error liftMap coefficient
    change w + increment h a v - (w+1) - d*residue h a/w = _
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hm := mul_le_mul hd (projection_model hi hs hw') (norm_nonneg _) end_constants.1.le
  change ‖increment h a v - 1 - d*v‖ ≤ slopeBound*‖v‖^2 at ht
  change ‖d‖ * ‖v-residue h a/w‖ ≤ _ at hm
  have hv : ‖v‖^2 ≤ _ := projection_square hi hs hw'
  simp only [cauchyBound,remainderBound,slopeBound] at hm ht ⊢
  linarith [sq_nonneg (‖w‖⁻¹),norm_nonneg a]

end LeanLibrary.LiftDrift

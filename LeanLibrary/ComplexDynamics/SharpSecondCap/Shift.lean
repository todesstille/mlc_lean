module

public import LeanLibrary.ComplexDynamics.TunedRayOffsets.Result

/-! Resolve the heights of the two edges separately before the next passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SharpSecondCap

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

open LeanLibrary.SecondAccessCap

open LeanLibrary.TunedRayOffsets

variable {x σ r : ℝ}

theorem shift (hq : 3 ≤ q) (hm : 4 ≤ m)
    (hx : x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ))
    (hσ : σ = 1 ∨ σ = -1) (hr : r ∈ ({1,(2:ℝ)^q} : Set ℝ)) :
    1 ≤ r ∧ |x+σ*r*firstAngle (q*m)-x| < 2*(r/2^(q*m)) ∧
      2*(r/2^(q*m)) ≤ top q m ∧ x+σ*r*firstAngle (q*m) ∈ Ico (0:ℝ) 1 := by
  have ha : 8 ≤ (2:ℝ)^q :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) hq)
  have hb : (2:ℝ)^q ≤ 2^(q*m) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  have hr' : 1 ≤ r ∧ r ≤ (2:ℝ)^q := by
    simp only [mem_insert_iff,mem_singleton_iff] at hr
    rcases hr with rfl|rfl <;> constructor <;> linarith
  have hr₀ : 0 < r := by linarith [hr'.1]
  have hd : 0 < (2:ℝ)^(q*m)-1 := by linarith
  have he : |x+σ*r*firstAngle (q*m)-x| < 2*(r/2^(q*m)) := by
    rw [add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos hr₀,
      show |σ| = 1 by rcases hσ with rfl|rfl <;> norm_num,one_mul,
      firstAngle,abs_of_pos (by positivity),← mul_div_assoc,← mul_div_assoc,
      div_lt_div_iff₀ hd (by positivity)]
    nlinarith [mul_pos hr₀ (show 0 < (2:ℝ)^(q*m)-2 by linarith)]
  have hg : 2*(r/2^(q*m)) ≤ top q m := by
    rw [top,← mul_div_assoc,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
      show q*m = q*(m-2)+q*2 by rw [← Nat.mul_add];congr 1;omega,pow_add,pow_mul (2:ℝ) q 2,one_mul,
      mul_comm (2*r)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hr'.2]) (by positivity)
  have hf : 0 < (2:ℝ)^q-1 := by linarith
  have hi : top q m ≤ firstAngle q := by
    rw [top,← one_div,firstAngle]
    exact one_div_le_one_div_of_le hf ((sub_le_self _ one_pos.le).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))))
  have hj : 3*firstAngle q < 1 := by
    rw [firstAngle,← mul_div_assoc,div_lt_one hf]
    linarith
  refine ⟨hr'.1,he,hg,?_⟩
  have hh := abs_lt.mp (he.trans_le (hg.trans hi))
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl <;> constructor <;> linarith [show 0 < firstAngle q by
    unfold firstAngle;positivity]

end LeanLibrary.SharpSecondCap

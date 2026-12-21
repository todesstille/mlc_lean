module

public import LeanLibrary.ComplexDynamics.SecondAccessCap.Angles

/-! SecondAccessCap — Section. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondAccessCap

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

def top (q m : ℕ) := ((2:ℝ)^(q*(m-2)))⁻¹

theorem section_bound :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ {P Q : Root},
    P.point = plane q 0 → Q ≠ cusp → (Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) →
    ∀ {a d n}, WakeData a d n (P.tune Q).point →
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ t ∈ Icc (ε*top q m) (top q m),
      ∀ y ∈ Icc a d, (q:ℝ)^3 * (m:ℝ)^2 *
        dist (parameterRay (direction y) t) (plane q (e/m)) ≤ L := by
  intro ε hε hε'
  obtain ⟨B,hB,h⟩ := localization
  let A := 1 + (2*Real.pi*(1/ε))^2
  have ha : 1 ≤ A := le_add_of_nonneg_right (sq_nonneg _)
  have hc := ExteriorCone.positive A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(B+3)))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (max A ε⁻¹)))))
  refine ⟨(ExteriorCone.factor A)^2*(84*(B+3)),by positivity,N+4,?_⟩
  intro q hq m hm P Q hp hg hq' a d n hw
  obtain ⟨b,hb,hb'⟩ := angles (by omega) hp (by omega) hg hq' hw
  obtain ⟨e,he,hu⟩ := (hN q (by omega)).1 _ hb
  have ha' := (le_max_left _ _).trans (hN q (by omega)).2.2
  have hε'' := (le_max_right _ _).trans (hN q (by omega)).2.2
  have hm' := (hN m (by omega)).2.1
  have hr : plane q (e/m) ∈ mandelbrotSet := by
    refine closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
      (BottomCut.upper_cardioid ?_)
    rcases he with rfl|rfl <;> simp [Complex.div_im]
  have h₀ : 0 < top q m := by unfold top;positivity
  refine ⟨e,he,?_⟩
  intro t ht y hy
  have ht' : 0 < t := (mul_pos hε h₀).trans_le ht.1
  have hA : A*t ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ A))
    rw [top,← div_eq_mul_inv,div_le_one (by positivity)]
    exact ha'.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
  have ht'' : t ∈ Window q m 3 := by
    constructor
    · apply le_trans _ ht.1
      rw [top,show q*(m+3) = q*(m-2)+q*5 by rw [← Nat.mul_add];congr 1;omega,
        pow_add,mul_inv_rev]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [inv_le_comm₀ (by positivity) hε]
      exact hε''.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
    exact ht.2.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left q (by omega))))
  obtain ⟨x,hx,hx'⟩ := hb' _ hy
  have hd : |x-b| ≤ (1/ε)*t := by
    rw [one_div] at hx'
    apply hx'.le.trans
    rw [one_div,le_inv_mul_iff₀ hε]
    exact ht.1
  have hz := propagate ha ht' hA hr (radius_factor hd)
  rw [← hx]
  apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (q:ℝ)^3 * (m:ℝ)^2)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [Nat.cast_ofNat] using hu 3 m (by simpa only [Nat.cast_ofNat] using hm') t ht''

end LeanLibrary.SecondAccessCap

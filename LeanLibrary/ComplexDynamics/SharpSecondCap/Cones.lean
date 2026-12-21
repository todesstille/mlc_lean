module

public import LeanLibrary.ComplexDynamics.SharpSecondCap.Shift

/-! SharpSecondCap — Cones. -/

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

theorem cone_bound :
    ∀ ε : ℝ, 0 < ε → ∃ L > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N,
    ∀ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
    ∀ t ∈ Icc (ε/2^(q*m)) (top q m), ∀ x : ℝ, |x-b| ≤ (2/ε)*t →
      (q:ℝ)^3 * (m:ℝ)^2 * dist (parameterRay (direction x) t) (plane q (e/m)) ≤ L := by
  intro ε hε
  obtain ⟨B,hB,h⟩ := localization
  let A := 1 + (2*Real.pi*(2/ε))^2
  have ha : 1 ≤ A := le_add_of_nonneg_right (sq_nonneg _)
  have hc := ExteriorCone.positive A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(B+3)))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (max A ε⁻¹)))))
  refine ⟨(ExteriorCone.factor A)^2*(84*(B+3)),by positivity,N+4,?_⟩
  intro q hq m hm b hb
  obtain ⟨e,he,hu⟩ := (hN q (by omega)).1 _ hb
  have ha' := (le_max_left _ _).trans (hN q (by omega)).2.2
  have hε'' := (le_max_right _ _).trans (hN q (by omega)).2.2
  have hm' := (hN m (by omega)).2.1
  have hr : plane q (e/m) ∈ mandelbrotSet := by
    refine closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
      (BottomCut.upper_cardioid ?_)
    rcases he with rfl|rfl <;> simp [Complex.div_im]
  refine ⟨e,he,?_⟩
  intro t ht x hd
  have ht' : 0 < t := (div_pos hε (by positivity)).trans_le ht.1
  have hA : A*t ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ A))
    rw [top,← div_eq_mul_inv,div_le_one (by positivity)]
    exact ha'.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
  have ht'' : t ∈ Window q m 3 := by
    constructor
    · apply le_trans _ ht.1
      rw [Nat.mul_add,pow_add,mul_inv_rev,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [inv_le_comm₀ (by positivity) hε]
      exact hε''.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
    exact ht.2.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left q (by omega))))
  have hz := propagate ha ht' hA hr (radius_factor hd)
  apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (q:ℝ)^3 * (m:ℝ)^2)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [Nat.cast_ofNat] using hu 3 m (by simpa only [Nat.cast_ofNat] using hm') t ht''

end LeanLibrary.SharpSecondCap

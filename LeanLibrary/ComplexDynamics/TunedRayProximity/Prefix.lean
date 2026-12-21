module

public import LeanLibrary.ComplexDynamics.RayPhaseWindow.Result

/-! Uniform angular proximity of the characteristic rays at a unit-fraction attachment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayProximity

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate

/-- If the two target angles have the same first k bits, the tuned
angles share k entire words of the parent. -/
theorem common_prefix (h : P ≠ cusp) (g : Q ≠ cusp)
    (hu : ∀ i < k, bit g j i = b) (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hs' : direction s = ray (nonunit_tune h Q) j) (ht' : direction t = ray h b) :
    dist s t < 1 / 2^(P.time*k) := by
  apply binary_precision hs ht
  intro i hi
  have he := Nat.div_add_mod i P.time
  have hl := Nat.mod_lt i P.positive
  have hd : i/P.time < k := (Nat.div_lt_iff_lt_mul P.positive).mpr (by rwa [Nat.mul_comm])
  rw [hs',ht',← he]
  change bit (nonunit_tune h Q) j _ = bit h b _
  rw [bit_substitution h g j _ _ hl,hu _ hd]
  have hw := (frame h).wake
  have hp : squareIter P.time (ray h b) = ray h b :=
    by
      have hh := ray_mem h b
      rw [root_access hw] at hh
      rw [← (frame h).length]
      exact (endpoint_fixed hw hh).eq
  have hi' (a : ℕ) : squareIter (P.time*a) (ray h b) = ray h b := by
    induction a with
    | zero => simp [squareIter]
    | succ a ih =>
      rw [Nat.mul_succ,square_comp,ih,hp]
  unfold bit
  rw [square_comp,hi']

theorem small_bit (hi : i < m-2)
    (ht : t ∈ ({firstAngle m, 2*firstAngle m} : Set ℝ)) :
    circleBit (squareIter i (direction t)) = false := by
  have ha : (2:ℝ)^(i+2) < 2^m - 1 := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+2+1 ≤ m by omega)
    rw [pow_succ] at hh
    linarith [one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by omega : i+2 ≠ 0)]
  have he : 0 < (2:ℝ)^m-1 := lt_trans (by positivity) ha
  have hd : 0 < t ∧ t ≤ 2/(2^m-1) := by
    simp only [mem_insert_iff,mem_singleton_iff,firstAngle] at ht
    rcases ht with rfl|rfl
    · exact ⟨by positivity,div_le_div_of_nonneg_right (by norm_num) he.le⟩
    rw [← mul_div_assoc,mul_one]
    exact ⟨by positivity,le_rfl⟩
  have hg : (2:ℝ)^i * t < 1/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd.2 (by positivity))
    rw [← mul_div_assoc,div_lt_div_iff₀ he (by norm_num)]
    rw [pow_add] at ha
    linarith
  rw [← angle_power,angleAfter,bit_value ⟨mul_nonneg (by positivity) hd.1.le,by linarith⟩]
  exact decide_eq_false hg.not_ge

end LeanLibrary.TunedRayProximity

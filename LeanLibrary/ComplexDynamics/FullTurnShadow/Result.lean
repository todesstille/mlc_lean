module

public import LeanLibrary.ComplexDynamics.FullTurnShadow.Difference

/-! FullTurnShadow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnShadow

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.SymmetricDrift

variable {L p x : ℕ → ℂ} {c : ℂ}

theorem shadow (m : Model D K k L p) (hD : Deep D K) (hc : ‖c‖ ≤ K)
    (f : Motion D K k L p x c) (h₀ : 4*K * ‖x 0-L 0‖ ≤ D) (hi : i ≤ k) :
    ‖deviation D k L x c i - (x 0-L 0)‖ ≤
      loss K * ∑ j ∈ Finset.range i, charge D k j ∧
    2*K * ‖deviation D k L x c i‖ ≤ D := by
  have hk := m.bound
  have hh : 0 ≤ K := by linarith
  have hl : 0 ≤ loss K := by unfold loss; positivity
  induction i with
  | zero =>
    simp only [deviation,primitive,depth,Nat.zero_min,harm_zero,Complex.ofReal_zero,
      mul_zero,sub_zero,sub_self,norm_zero,Finset.range_zero,Finset.sum_empty,le_refl,true_and]
    linarith [hD.unit]
  | succ i ih =>
    obtain ⟨hl',hb⟩ := ih (by omega)
    rw [Finset.sum_range_succ,mul_add,add_comm _ (loss K * charge D k i)]
    have ha := (norm_sub_le_norm_sub_add_norm_sub _ (deviation D k L x c i) _).trans
      (add_le_add (difference m hD hc f hi hb) hl')
    refine ⟨ha,?_⟩
    rw [add_comm (loss K * charge D k i),← mul_add,← Finset.sum_range_succ] at ha
    have hg := ha.trans (mul_le_mul_of_nonneg_left (charge_partial hD.unit hi) hl)
    have ht := (norm_le_norm_sub_add (deviation D k L x c (i+1)) (x 0-L 0)).trans
      (add_le_add_left hg _)
    linarith [mul_le_mul_of_nonneg_left ht hh,hD.sum]

/-- At the endpoint the entire harmonic correction vanishes. -/
theorem full_turn (m : Model D K k L p) (hD : Deep D K) (hc : ‖c‖ ≤ K)
    (f : Motion D K k L p x c) (h₀ : 4*K * ‖x 0-L 0‖ ≤ D) :
    (∀ i ≤ k, D+(depth k i:ℝ) ≤ 2*K * ‖x i‖) ∧
    ‖(x k-x 0)-(L k-L 0)‖ ≤ 9 * loss K := by
  refine ⟨fun i hi => far m hD hc hi (shadow m hD hc f h₀ hi).2,?_⟩
  have : 0 ≤ K := zero_le_one.trans m.bound
  have h := (shadow m hD hc f h₀ (le_refl k)).1.trans
    (mul_le_mul_of_nonneg_left (charge_total hD.unit k) (by unfold loss;positivity))
  rw [show (x k-x 0)-(L k-L 0) = (x k-L k)-(x 0-L 0) by ring,mul_comm]
  simpa [deviation,primitive,depth] using h

end LeanLibrary.FullTurnShadow

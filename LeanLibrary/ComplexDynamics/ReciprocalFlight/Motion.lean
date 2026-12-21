module

public import LeanLibrary.ComplexDynamics.ReciprocalFlight.Path

/-! ReciprocalFlight — Motion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReciprocalFlight

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

theorem radius_input (h : Window D B k a s) (hi : i < k) (hf : f ∈ baseClass)
    (ht : 2*K*B < radius*D) (hK : 1 ≤ K) (hn : D ≤ 2*K*‖path f a z i‖) :
    let w := turn a * (twist f (turn a))^[i] z
    w ≠ 0 ∧ ‖w‖ < radius ∧ ‖w‖*‖path f a z i‖ ≤ B := by
  intro w
  have hx : 0 < ‖path f a z i‖ :=
    pos_of_mul_pos_right ((zero_lt_one.trans_le h.deep).trans_le hn) (by linarith)
  have hw : w ≠ 0 := by
    intro he
    rw [shift,show turn a * (twist f (turn a))^[i] z = 0 from he] at hx
    simp [transit,invertAt] at hx
  have hb : ‖w‖ * ‖path f a z i‖ ≤ B := by
    rw [shift,norm_mul (turn a ^ (i+1)),mul_left_comm]
    have he := (mul_le_mul_of_nonneg_left (transit_bound hf w) (norm_nonneg w))
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)] at he
    exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (powers_bound h hi)
  refine ⟨hw,?_,hb⟩
  have hp := mul_le_mul_of_nonneg_left hn (show 0 ≤ radius from radius_pos.le)
  have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*K by linarith)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*K*‖path f a z i‖ by linarith [h.deep])
  linarith

theorem actual_motion (h : Window D B k a s) (hf : f ∈ baseClass)
    (ht : 2*K*B < radius*D) (hK : 1 ≤ K) (hL : constant*B^3 ≤ K) (z : ℂ) :
    Motion D K k (affine D a) (phase a) (path f a z) (slopeTerm f) := by
  intro i hi hx
  let w := turn a * (twist f (turn a))^[i] z
  let t := turn a ^ (i+1)
  have ht' : t ≠ 0 := pow_ne_zero _ (turns_nz _)
  obtain ⟨hn,hs,hb⟩ := radius_input h hi hf ht hK hx
  have hg : slopeTerm f * (phase a i / path f a z i) = t * (drift f 0 * w) := by
    rw [shift]
    change slopeTerm f * (t^2 / (t * transit f w)) = _
    have := coeff_ne hf
    unfold slopeTerm transit invertAt
    field_simp
  have hv : path f a z (i+1) = t * transit f (f w) := by
    rw [path,iterate_succ_apply']; rfl
  rw [hg,hv,increment D h.rot,show path f a z i = t * transit f w from shift _ _ _ _]
  rw [show t*transit f (f w) - t*transit f w - turn a^(i+1) - t*(drift f 0*w) =
    t*(transit f (f w)-transit f w-1-drift f 0*w) by change _ - t - _ = _;ring]
  rw [← show path f a z i = t * transit f w from shift _ _ _ _,norm_mul]
  have hr := (expansion hf hs hn).2
  have hs' : ‖t‖ ≤ B := powers_bound h hi
  have : 0 < constant := constant_pos
  have : 0 ≤ B := zero_le_one.trans h.ctrl.bound
  calc
    _ ≤ B * (constant * ‖w‖^2) * ‖path f a z i‖^2 := by gcongr
    _ = constant * B * (‖w‖*‖path f a z i‖)^2 := by ring
    _ ≤ constant * B * B^2 := by gcongr
    _ = constant * B^3 := by ring
    _ ≤ K := hL

end LeanLibrary.ReciprocalFlight

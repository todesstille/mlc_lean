module

public import LeanLibrary.ComplexDynamics.InfinityJet.Result

/-! Complete signed turns for the actual maps of the base class. -/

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

/-- Reciprocal coordinate with rotation removed. -/
def path (f : ℂ → ℂ) (a z : ℂ) (i : ℕ) :=
  turn a ^ i * transit f ((twist f (turn a))^[i] z)

@[simp] theorem path_zero (f : ℂ → ℂ) (a z : ℂ) : path f a z 0 = transit f z := by
  simp [path]

theorem powers_bound (h : Window D B k a s) (hi : i ≤ k) : ‖turn a ^ i‖ ≤ B := by
  rw [← powers]
  apply h.ctrl.rot
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ k)
    (norm_nonneg _)).trans (by linarith [h.rot.speed])

theorem measure (hf : f ∈ baseClass) (h : Window D B k a s) (hi : i ≤ k) (z : ℂ) :
    ‖(twist f (turn a))^[i] z‖ * ‖path f a z i‖ ≤ B := by
  let w := (twist f (turn a))^[i] z
  have he : ‖w‖ * ‖transit f w‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (transit_bound hf w) (norm_nonneg _)).trans ?_
    by_cases hw : w = 0
    · simp [hw]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  rw [path,norm_mul,mul_left_comm]
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (powers_bound h hi)

theorem shift (f : ℂ → ℂ) (a z : ℂ) (i : ℕ) :
    path f a z i = turn a ^ (i+1) * transit f (turn a * (twist f (turn a))^[i] z) := by
  simp only [path,transit,invertAt,pow_succ,mul_inv]
  have := turns_nz a
  field_simp

end LeanLibrary.ReciprocalFlight

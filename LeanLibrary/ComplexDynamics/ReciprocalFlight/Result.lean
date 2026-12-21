module

public import LeanLibrary.ComplexDynamics.ReciprocalFlight.Length

/-! ReciprocalFlight — Result. -/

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

/-- The shooting function is holomorphic where the physical orbit and
both endpoint markings are. Its zero is equivalent to exact arrival. -/
def defect (f : ℂ → ℂ) (a z y : ℂ) (k : ℕ) :=
  path f a z k - turn a^k * transit f y

theorem hit (hf : f ∈ baseClass) : defect f a z y k = 0 ↔
    (twist f (turn a))^[k] z = y := by
  rw [defect,sub_eq_zero,path,mul_right_inj' (pow_ne_zero _ (turns_nz _))]
  exact (show LeftInverse (transit f) (transit f) from transit_involution hf).injective.eq_iff

theorem shoot (b : Level B K D) (ht : Long B D k) (h : Window D B k a s)
    (hf : f ∈ baseClass) (hx : 4*K * ‖transit f z - D‖ ≤ D)
    (hy : 4*K * ‖transit f y + D‖ ≤ D) :
    (∀ i ≤ k, (twist f (turn a))^[i] z ≠ 0 ∧ ‖(twist f (turn a))^[i] z‖ < radius) ∧
    ‖defect f a z y k - (s+2*D)‖ ≤ D/1024 := by
  obtain ⟨hl,hr⟩ := flight b h hf hx
  obtain ⟨h₁,h₂⟩ := ht.accuracy h
  have hk := b.toBounds.large
  have hd := b.enough.unit
  have hx' : ‖transit f z - D‖ ≤ D/8192 := by nlinarith [norm_nonneg (transit f z - D)]
  have hy' : ‖transit f y + D‖ ≤ D/8192 := by nlinarith [norm_nonneg (transit f y + D)]
  have hy₀ : ‖transit f y‖ ≤ 2*D := by
    have hh := norm_le_norm_sub_add (transit f y) (-(D:ℂ))
    rw [sub_neg_eq_add,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hh
    linarith
  refine ⟨hl,?_⟩
  have hh : ‖(turn a ^ k - 1)*transit f y‖ ≤ 1/8192*(2*D) := by
    rw [norm_mul];exact mul_le_mul h₂ hy₀ (norm_nonneg _) (by norm_num)
  rw [show defect f a z y k - (s+2*D) =
    ((path f a z k - (transit f z+s))+(transit f z-D)) -
    ((turn a^k-1)*transit f y+(transit f y+D)) by unfold defect;ring]
  exact (norm_sub_le_of_le ((norm_add_le _ _).trans (add_le_add hr hx'))
    ((norm_add_le _ _).trans (add_le_add hh hy'))).trans (by linarith [b.precision])

end LeanLibrary.ReciprocalFlight

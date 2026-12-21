module

public import LeanLibrary.ComplexDynamics.SymmetricDrift.Result

/-! Long flights in reciprocal coordinates, with uniform endpoint error. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnShadow

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.SymmetricDrift

variable {L p x : ℕ → ℂ} {c : ℂ}

/-- Estimates required only of the affine motion and the rotating phase. -/
structure Model (D K : ℝ) (k : ℕ) (L p : ℕ → ℂ) : Prop where
  bound : 1 ≤ K
  far : ∀ i ≤ k, D+(depth k i:ℝ) ≤ K * ‖L i‖
  phase : ∀ i < k, ‖p i-1‖ ≤ K * (D+(arm k i:ℝ)) * (k:ℝ)⁻¹
  ends : ∀ i < k, ‖L i-side k i * ((D+(arm k i:ℝ) : ℝ) : ℂ)‖ ≤
    K * (D+(D+(arm k i:ℝ))^2*(k:ℝ)⁻¹)

/-- Only needed where a local expansion at infinity is valid. -/
def Motion (D K : ℝ) (k : ℕ) (L p x : ℕ → ℂ) (c : ℂ) : Prop :=
  ∀ i < k, D ≤ 2*K * ‖x i‖ →
    ‖(x (i+1)-x i)-(L (i+1)-L i)-c*(p i/x i)‖ * ‖x i‖^2 ≤ K

def deviation (D : ℝ) (k : ℕ) (L x : ℕ → ℂ) (c : ℂ) (i : ℕ) :=
  x i - L i - c * primitive D k i

def loss (K : ℝ) := 3*(4*K)^3+2*(4*K)

structure Deep (D K : ℝ) : Prop where
  unit : 1 ≤ D
  slow : 4*K^2 ≤ D
  sum : 4*K * (9*loss K) ≤ D

theorem deep (K : ℝ) : ∀ᶠ D in atTop, Deep D K := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*K^2),
    eventually_ge_atTop (4*K*(9*loss K))] with D h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

end LeanLibrary.FullTurnShadow

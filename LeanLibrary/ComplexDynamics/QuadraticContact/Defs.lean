module

public import LeanLibrary.ComplexDynamics.QuadraticContact.PetalChart
public import LeanLibrary.ComplexDynamics.Satellite.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.Positivity

/-!
# Quadratic petals and critical visits

The normalization for the direction u is (-ν A) u^ν = 1, where A is the
first nonlinear coefficient of the long return. The exponent in the
chart uses the principal logarithm throughout the right half-plane.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

/-- The first return in a translated parameter. -/
def family (c : ℂ) (p : ℕ) (t : ℂ) := (quadraticMap (c + t))^[p]

/-- Points for which some forward iterate reaches S, allowing time zero. -/
def visits (g : ℂ → ℂ) (S : Set ℂ) : Set ℂ :=
  {z | ∃ n : ℕ, g^[n] z ∈ S}

/-- A petal in a prescribed direction for the m-th iterate of z ↦ z²+c.
All the analytic estimates come from the adapted PaperLib construction. -/
structure Chart (c a u : ℂ) (ν m : ℕ) where
  R : ℝ
  M : ℝ
  ε : ℝ
  ι : ℂ → ℂ
  F : ℂ → ℂ
  Φ : ℂ → ℂ
  radius : 0 < R
  nonneg : 0 ≤ M
  exponent : 0 < ε
  small : M * R ^ (-ε) < 1 / 2
  formula : ι = fun W => a + u * exp (-(log W / (ν : ℂ)))
  analytic : AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re}
  size : ∀ W : ℂ, 0 < W.re → ‖ι W - a‖ = ‖u‖ * ‖W‖ ^ (-ε)
  regular : ∀ W : ℂ, 0 < W.re → deriv ι W ≠ 0
  diff : DifferentiableOn ℂ F {W : ℂ | R < W.re}
  error : ∀ W : ℂ, R < W.re → ‖F W - W - 1‖ ≤ M * W.re ^ (-ε)
  semi : ∀ W : ℂ, R < W.re → ι (F W) = (quadraticMap c)^[m] (ι W)
  coord : Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re}
  distortion : ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2

variable {c a u : ℂ} {ν m : ℕ}

def Chart.petal (C : Chart c a u ν m) : Set ℂ :=
  C.ι '' {W : ℂ | C.R < W.re}

/-- Admissible labels for a given leading coefficient. -/
def direction (ν : ℕ) (A u : ℂ) : Prop :=
  u ≠ 0 ∧ (-(ν : ℂ) * A) * u ^ ν = 1

/-- At time k the critical orbit enters the m-step basin of a. -/
def phase (g : ℂ → ℂ) (a : ℂ) (m k : ℕ) : Prop :=
  Tendsto (fun n : ℕ => g^[m * n + k] 0) atTop (𝓝 a)

theorem chart_exists {A : ℂ} {h : ℂ → ℂ}
    (ht : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[m]) a ν)
    (hh : AnalyticAt ℂ h a) (hv : h a = A)
    (he : (fun z => (quadraticMap c)^[m] z - z) =ᶠ[𝓝 a] fun z => (z - a) ^ (ν + 1) * h z)
    (hu : direction ν A u) : Nonempty (Chart c a u ν m) := by
  obtain ⟨R, M, ε, ι, F, Φ, hι, hR, hM, hε, hs, ha, hn, hd, hf, he', hsem, hc, hΦ⟩ :=
    chart_for_root ((differentiable_quadraticMap c).iterate m) ht hh hv he hu.1 hu.2
  exact ⟨⟨R, M, ε, ι, F, Φ, hR, hM, hε, hs, hι, ha, hn, hd, hf, he', hsem, hc, hΦ⟩⟩

end LeanLibrary.QuadraticContact

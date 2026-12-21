module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Multipliers and quadratic differentials for z ↦ z²+c

The derivative is taken with respect to the translated parameter t = c' − c.
A quadratic differential H(z) dz² is represented by its coefficient H.
Its values at the poles play no role. Every integral is over a set avoiding
the poles, with the area measure on the complex plane.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

/-- Multiplier of a marked point for the p-th iterate. -/
def multiplier (c : ℂ) (p : ℕ) (x : ℂ → ℂ) (t : ℂ) : ℂ :=
  deriv (family c p t) (x t)

/-- Initial segment of a noncritical cycle and its derivative products.
Only indices up to p are used. -/
structure Cycle (c : ℂ) (p : ℕ) (z d : ℕ → ℂ) : Prop where
  pos : 0 < p
  step : ∀ i < p, z (i+1) = quadraticMap c (z i)
  close : z p = z 0
  first : ∀ i < p, z i = z 0 → i = 0
  start : d 0 = 1
  chain : ∀ i < p, d (i+1) = 2 * z i * d i
  regular : ∀ i ≤ p, d i ≠ 0
  nonzero : ∀ i < p, z i ≠ 0

/-- The polar parts used in the multiplier variation formula. -/
def polar (a b w : ℂ) : ℂ := 1 / (w - a)^2 + b / (w - a)

def form (p : ℕ) (z u : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range p, polar (z i) (u i) w

def poles (p : ℕ) (z : ℕ → ℂ) : Set ℂ := z '' (↑(Finset.range p) : Set ℕ)

/-- Adjoint equation for the coefficients of the simple poles. -/
def Adj (p : ℕ) (z u : ℕ → ℂ) : Prop :=
  u p = u 0 ∧ ∀ i < p, u (i+1) = u i / (2 * z i) - 1 / (2 * (z i)^2)

/-- The equation f_*H = H after multiplication by the complex Jacobian.
It is imposed off the critical point and the preimages of the poles. -/
def Invariant (c : ℂ) (P : Set ℂ) (H : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, w ≠ 0 → quadraticMap c w ∉ P →
    (2 * w)^2 * H (quadraticMap c w) = H w + H (-w)

/-- One representative of each pair {w,−w}. -/
def half : Set ℂ := {w | 0 < w.re ∨ w.re = 0 ∧ 0 ≤ w.im}

def jac (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (2 * w)).restrictScalars ℝ

def mass (H : ℂ → ℂ) (S : Set ℂ) : ℝ := ∫ w in S, ‖H w‖

/-- Small disks with radii transported by the derivative products. -/
def holes (p : ℕ) (z : ℕ → ℂ) (r : ℕ → ℝ) (t : ℝ) : Set ℂ :=
  ⋃ i ∈ Finset.range p, ball (z i) (t * r i)

def cut (p : ℕ) (z : ℕ → ℂ) (r : ℕ → ℝ) (R t : ℝ) : Set ℂ :=
  closedBall 0 R \ holes p z r t

/-- Differential is nonzero somewhere beyond each prescribed radius. -/
def UnboundedSupport (H : ℂ → ℂ) : Prop := ∀ M : ℝ, ∃ w : ℂ, M < ‖w‖ ∧ H w ≠ 0

/-- An analytic multiplier coordinate and a local inverse, as germs. -/
structure Coordinate (f : ℂ → ℂ) (x : ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f x
  regular : deriv f x ≠ 0
  inverse : AnalyticAt ℂ g (f x)
  left : ∀ᶠ t in 𝓝 x, g (f t) = t
  right : ∀ᶠ y in 𝓝 (f x), f (g y) = y
  univalent : ∃ U ∈ 𝓝 x, InjOn f U
  inverse_univalent : ∃ V ∈ 𝓝 (f x), InjOn g V

end LeanLibrary.MultiplierRegularity

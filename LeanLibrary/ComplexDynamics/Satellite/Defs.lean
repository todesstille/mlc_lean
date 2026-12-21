module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Analytic.Order
public import TauCeti.Analysis.Contour.Argument.PowerSum
public import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.Analysis.Contour.Residue.Theorem
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Local data for the satellite multiplier formula

The parameter is centred at zero. The map `f t` represents one return of the
parent orbit, so `q` is the relative period. The new cycle need not admit a
single-valued choice of one point as the parameter varies.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

abbrev Family := ℂ → ℂ → ℂ

def step (f : Family) (n : ℕ) (p : ℂ × ℂ) : ℂ := (f p.1)^[n] p.2

def gap (g : ℂ → ℂ) (q : ℕ) (z : ℂ) : ℂ := z - g^[q] z

def rootsIn (g : ℂ → ℂ) (q : ℕ) (c : ℂ) (R : ℝ) : Multiset ℂ :=
  AnalyticOnNhd.zeroMultiset (gap g q) (ball c R)

def orbit (g : ℂ → ℂ) (q : ℕ) (b : ℂ) : Finset ℂ :=
  (Finset.range q).image fun i => g^[i] b

/-- The multiplier of the old point for the long return. -/
def old (f : Family) (a : ℂ → ℂ) (q : ℕ) (t : ℂ) : ℂ := deriv (f t) (a t) ^ q

def totalIndex (g : ℂ → ℂ) (q : ℕ) (c : ℂ) (R : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (fun z => (gap g q z)⁻¹) c R

def resolved (q : ℕ) (A J : ℂ → ℂ) (t : ℂ) : ℂ :=
  1 - (q : ℂ) * (A t - 1) / (1 + J t * (A t - 1))

def turn (t : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)

/-- The primitive multiplier and the order of the long return are local inputs. -/
structure Collision (f : Family) (q : ℕ) (c : ℂ) : Prop where
  period : 1 < q
  analytic : AnalyticAt ℂ (uncurry f) (0, c)
  fixed : f 0 c = c
  primitive : IsPrimitiveRoot (deriv (f 0) c) q
  order : analyticOrderAt (gap (f 0) q) c = ↑(q + 1)

/-- The analytic continuation of the old fixed point. -/
structure Parent (f : Family) (c : ℂ) (a : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ a 0
  value : a 0 = c
  fixed : ∀ᶠ t in 𝓝 (0 : ℂ), f t (a t) = a t

structure Window (f : Family) (q : ℕ) (c : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  regular : ∀ i ≤ q, ∀ z ∈ closedBall c R, AnalyticAt ℂ (step f i) (0, z)
  only : ∀ z ∈ closedBall c R, gap (f 0) q z = 0 → z = c

structure RegularSlice (f : Family) (q : ℕ) (c : ℂ) (R : ℝ) (t : ℂ) : Prop where
  regular : ∀ i ≤ q, ∀ z ∈ closedBall c R, AnalyticAt ℂ (step f i) (t, z)
  boundary : ∀ z ∈ sphere c R, gap (f t) q z ≠ 0

structure Slice (g : ℂ → ℂ) (q : ℕ) (c : ℂ) (R : ℝ) : Prop where
  regular : ∀ i ≤ q, AnalyticOnNhd ℂ (g^[i]) (closedBall c R)
  boundary : ∀ z ∈ sphere c R, gap g q z ≠ 0
  count : (rootsIn g q c R).card = q + 1

/-- An actual cycle, the complete list of fixed points in the closed disk,
simplicity and the common multiplier on the cycle. -/
structure Split (g : ℂ → ℂ) (q : ℕ) (c : ℂ) (R : ℝ) (a μ : ℂ) : Prop where
  fixed : g a = a
  inside : a ∈ ball c R
  simple : ∀ z ∈ closedBall c R, g^[q] z = z → deriv (g^[q]) z ≠ 1
  cycle : ∃ b : ℂ, minimalPeriod g b = q ∧
    (↑(orbit g q b) : Set ℂ) ⊆ ball c R ∧
    (∀ z ∈ closedBall c R, g^[q] z = z ↔ z = a ∨ z ∈ orbit g q b) ∧
    ∀ z ∈ orbit g q b, deriv (g^[q]) z = μ

theorem gap_analytic {g : ℂ → ℂ} {q : ℕ} {z : ℂ} (h : AnalyticAt ℂ (g^[q]) z) :
    AnalyticAt ℂ (gap g q) z := analyticAt_id.fun_sub h

theorem gap_deriv {g : ℂ → ℂ} {q : ℕ} {z : ℂ} (h : AnalyticAt ℂ (g^[q]) z) :
    deriv (gap g q) z = 1 - deriv (g^[q]) z :=
  ((hasDerivAt_id' z).sub h.differentiableAt.hasDerivAt).deriv

end LeanLibrary.Satellite

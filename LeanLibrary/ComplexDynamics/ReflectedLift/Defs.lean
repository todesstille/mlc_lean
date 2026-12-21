module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Result
public import LeanLibrary.ComplexDynamics.SectorReflection.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.SectorReflection
open scoped ComplexConjugate

structure ReflectedReturn (f R p : ℂ → ℂ) (V : Set ℂ) (W : ℝ)
    (x a : ℂ) (n t : ℕ) : Prop where
  positive : 0 < t
  count : n ≤ t
  time : n * (W - 3/2) ≤ (t : ℝ)
  mark : mirror p a = x
  path : Segment (mirror f) (reflectSet V \ {0}) a t
  closed : (mirror f)^[t] a = a
  multiplier : deriv ((mirror f)^[t]) a = deriv ((mirror R)^[n]) x

structure ReflectedOrbit (f R p : ℂ → ℂ) (V : Set ℂ) (W : ℝ)
    (n : ℕ) (T : ℕ → ℕ) : Prop where
  start : T 0 = 0
  marks : ∀ i ≤ n, mirror p ((mirror f)^[T i] criticalValue) = (mirror R)^[i] criticalValue
  time : ∀ i < n, T i < T (i+1) ∧ W-3/2 ≤ (T (i+1) : ℝ) - T i
  path : Segment (mirror f) (reflectSet V \ {0}) criticalValue (T n)

end LeanLibrary.ReflectedLift

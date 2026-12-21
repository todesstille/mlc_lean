module

public import LeanLibrary.ComplexDynamics.ReflectedLift.Defs

public section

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

theorem reflected_multiplier {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {x a : ℂ} {n t : ℕ}
    (h : LiftedReturn P R (conj x) a n t)
    (hf : deriv ((mirror f)^[t]) (conj a) = conj (deriv (f^[t]) a))
    (hr : deriv ((mirror R)^[n]) (conj (conj x)) = conj (deriv (R^[n]) (conj x))) :
    deriv ((mirror f)^[t]) (conj a) = deriv ((mirror R)^[n]) x := by
  -- BEGIN PROOF
  rw [hf, h.multiplier]
  simpa using hr.symm
  -- END PROOF

end LeanLibrary.ReflectedLift

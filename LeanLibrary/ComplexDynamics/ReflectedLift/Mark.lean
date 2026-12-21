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

theorem reflected_marks {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R criticalValue criticalValue n T) (hc : conj criticalValue = criticalValue)
    (hf : ∀ i, (mirror f)^[i] = mirror (f^[i]))
    (hr : ∀ i, (mirror R)^[i] = mirror (R^[i])) :
    ∀ i ≤ n, mirror (project P) ((mirror f)^[T i] criticalValue) = (mirror R)^[i] criticalValue := by
  -- BEGIN PROOF
  intro i hi
  rw [hf, hr]
  simp only [mirror, Complex.conj_conj, hc, (h.marks i hi).2]
  -- END PROOF

end LeanLibrary.ReflectedLift

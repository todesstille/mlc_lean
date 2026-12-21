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

theorem positive_return {R : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {n : ℕ}
    (h : Returns (mirror R) (reflectSet U) x n)
    (ho : ∀ i < n, R^[i] (conj x) ∈ U \ {0}) (hi : (mirror R)^[n] = mirror (R^[n])) :
    Returns R U (conj x) n := by
  -- BEGIN PROOF
  refine ⟨h.positive, ho, ?_⟩
  have he := h.closed
  rw [hi, mirror] at he
  simpa only [Complex.conj_conj] using congrArg (fun z : ℂ => conj z) he
  -- END PROOF

end LeanLibrary.ReflectedLift

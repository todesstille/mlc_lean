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

theorem positive_orbit {R : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {n : ℕ}
    (h : ∀ i < n, (mirror R)^[i] x ∈ reflectSet U \ {0})
    (hi : ∀ i, (mirror R)^[i] = mirror (R^[i]))
    (hd : ∀ z, z ∈ reflectSet U \ {0} ↔ conj z ∈ U \ {0}) :
    ∀ i < n, R^[i] (conj x) ∈ U \ {0} := by
  -- BEGIN PROOF
  intro i hlt
  have hm := (hd _).mp (h i hlt)
  simpa [hi i, mirror] using hm
  -- END PROOF

end LeanLibrary.ReflectedLift

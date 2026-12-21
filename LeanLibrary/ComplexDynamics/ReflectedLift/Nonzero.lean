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

theorem reflect_domain {S : Set ℂ} {z : ℂ} :
    z ∈ reflectSet S \ {0} ↔ conj z ∈ S \ {0} := by
  -- BEGIN PROOF
  change (conj z ∈ S ∧ z ∉ ({0} : Set ℂ)) ↔ conj z ∈ S \ {0}
  simp only [Set.mem_sdiff, mem_singleton_iff]
  have he : conj z = 0 ↔ z = 0 := by
    constructor
    · intro h
      exact Complex.isometry_conj.injective (by simpa only [map_zero] using h)
    · intro h
      rw [h, map_zero]
  rw [he]
  -- END PROOF

end LeanLibrary.ReflectedLift

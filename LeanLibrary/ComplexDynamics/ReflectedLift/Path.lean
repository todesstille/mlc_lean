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

theorem mirror_segment {f : ℂ → ℂ} {V : Set ℂ} {a : ℂ} {t : ℕ}
    (hs : Segment f (V \ {0}) a t)
    (hi : ∀ i, (mirror f)^[i] (conj a) = conj (f^[i] a))
    (hd : ∀ z, z ∈ reflectSet V \ {0} ↔ conj z ∈ V \ {0}) :
    Segment (mirror f) (reflectSet V \ {0}) (conj a) t := by
  -- BEGIN PROOF
  intro i hle
  rw [hi i, hd]
  simpa using hs i hle
  -- END PROOF

end LeanLibrary.ReflectedLift

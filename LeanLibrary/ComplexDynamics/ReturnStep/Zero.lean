module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem avoid_fixed {f : ℂ → ℂ} {V : Set ℂ} {a : ℂ} {n : ℕ} (hf : f 0 = 0) (hs : Segment f V a n) (hn : f^[n] a ≠ 0) :
    Segment f (V \ {0}) a n := by
  -- BEGIN PROOF
  intro j hj
  refine ⟨hs j hj, ?_⟩
  intro hzero
  have he : f^[j] a = 0 := mem_singleton_iff.mp hzero
  apply hn
  calc
    f^[n] a = f^[n - j + j] a := by rw [Nat.sub_add_cancel hj]
    _ = f^[n - j] (f^[j] a) := iterate_add_apply f (n - j) j a
    _ = 0 := by
      rw [he]
      exact IsFixedPt.iterate (show IsFixedPt f 0 from hf) (n - j)
  -- END PROOF

end LeanLibrary.ReturnStep

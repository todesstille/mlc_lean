module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem join_segment {f : ℂ → ℂ} {V : Set ℂ} {a : ℂ} {m k : ℕ} (hm : Segment f V a m) (hk : Segment f V (f^[m] a) k) :
    Segment f V a (m+k) := by
  -- BEGIN PROOF
  intro j hj
  by_cases he : j ≤ m
  · exact hm j he
  · have hh := hk (j-m) (by omega)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : m ≤ j)] at hh
    exact hh
  -- END PROOF

end LeanLibrary.ReturnStep

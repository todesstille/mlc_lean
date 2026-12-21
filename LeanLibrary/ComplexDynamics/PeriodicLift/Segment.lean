module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Defs

public section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem return_segment {R : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {n : ℕ} (h : Returns R U x n) :
    Segment R U x n := by
  -- BEGIN PROOF
  intro i hi
  rcases hi.lt_or_eq with hi' | rfl
  · exact (h.orbit i hi').1
  · rw [h.closed]
    simpa only [iterate_zero_apply] using (h.orbit 0 h.positive).1
  -- END PROOF

end LeanLibrary.PeriodicLift

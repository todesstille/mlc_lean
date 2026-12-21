module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Defs

public section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

theorem compose_times {W : ℝ} {n t d : ℕ} (h : n ≤ t) (ht : n * (W - 3/2) ≤ (t : ℝ))
    (hd : 0 < d) (hs : W - 3/2 ≤ (d : ℝ)) :
    n+1 ≤ t+d ∧ (↑(n+1 : ℕ) : ℝ) * (W - 3/2) ≤ ((t+d : ℕ) : ℝ) := by
  -- BEGIN PROOF
  refine ⟨by omega, ?_⟩
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add ht hs
  -- END PROOF

end LeanLibrary.IteratedProjection

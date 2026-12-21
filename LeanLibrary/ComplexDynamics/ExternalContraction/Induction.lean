module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem uniform_neighbors {F : ℕ → ℂ → ℂ} (h0 : ∀ z ∈ seedDisk, ‖F 1 z - F 0 z‖ ≤ neighborBound 0)
    (hs : ∀ n : ℕ, ∀ z ∈ seedDisk, ‖F (n+1) (z^2) - F n (z^2)‖ ≤ neighborBound n →
      ‖F (n+2) z - F (n+1) z‖ ≤ neighborBound (n+1))
    (hi : ∀ z ∈ seedDisk, z^2 ∈ seedDisk) (n : ℕ) :
    ∀ z ∈ seedDisk, ‖F (n+1) z - F n z‖ ≤ neighborBound n := by
  -- BEGIN PROOF
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro z hz
    exact hs n z hz (ih (z ^ 2) (hi z hz))
  -- END PROOF

end LeanLibrary.ExternalContraction

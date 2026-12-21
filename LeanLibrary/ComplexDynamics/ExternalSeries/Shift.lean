module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem next_converges {c z : ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {s : ℕ → ℕ}
    (h : RootChain c F) (hs : LocalLimit F s g) (hz : z ∈ seedDisk) :
    Tendsto (fun n => F (s n + 1) z) atTop (𝓝 (g z)) := by
  -- BEGIN PROOF
  exact shifted_subsequence (u := fun n ↦ F n z) hs.subsequence
    (hs.converges z (seed_invariant hz).1) (fun n ↦ contraction h n hz) geometric_zero
  -- END PROOF

end LeanLibrary.ExternalSeries

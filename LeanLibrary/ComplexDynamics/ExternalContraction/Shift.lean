module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem shifted_subsequence {u : ℕ → ℂ} {s : ℕ → ℕ} {a : ℂ} (hs : StrictMono s)
    (ht : Tendsto (fun n => u (s n)) atTop (𝓝 a))
    (hd : ∀ n, ‖u (n+1) - u n‖ ≤ neighborBound n)
    (hz : Tendsto neighborBound atTop (𝓝 0)) :
    Tendsto (fun n => u (s n+1)) atTop (𝓝 a) := by
  -- BEGIN PROOF
  have hb : Tendsto (fun n => u (s n+1) - u (s n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hd (s n)) (hz.comp hs.tendsto_atTop)
  simpa only [sub_add_cancel, zero_add] using hb.add ht
  -- END PROOF

end LeanLibrary.ExternalContraction

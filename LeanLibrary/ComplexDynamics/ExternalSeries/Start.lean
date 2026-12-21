module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem limit_real {c : ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {s : ℕ → ℕ}
    (h : RootChain c F) (hs : LocalLimit F s g) : 1 ≤ (g 0).re := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (hs.converges 0 hz)
  exact ge_of_tendsto ht (Eventually.of_forall (fun n => (h.valid (s n)).start.2))
  -- END PROOF

end LeanLibrary.ExternalSeries

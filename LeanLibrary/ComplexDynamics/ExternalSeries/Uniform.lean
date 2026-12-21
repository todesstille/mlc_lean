module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem limit_bounded {c : ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {s : ℕ → ℕ}
    (h : RootChain c F) (hs : LocalLimit F s g) :
    ∀ z ∈ unitBall, ‖g z‖ ≤ 4 := by
  -- BEGIN PROOF
  intro z hz
  exact le_of_tendsto (hs.converges z hz).norm
    (Eventually.of_forall (fun n => (h.valid (s n)).bounded z hz))
  -- END PROOF

end LeanLibrary.ExternalSeries

module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem neighbor_identity {c : ℂ} {F : ℕ → ℂ → ℂ} (hc : RootChain c F)
    (n : ℕ) {z : ℂ} (hz : z ∈ unitBall) :
    (F (n+2) z - F (n+1) z) * (F (n+2) z + F (n+1) z) =
      F (n+1) (z^2) - F n (z^2) := by
  -- BEGIN PROOF
  calc
    _ = F (n+2) z ^ 2 - F (n+1) z ^ 2 := by ring
    _ = F (n+1) (z^2) - F n (z^2) := by
      rw [hc.step (n+1) z hz, hc.step n z hz, radicand, radicand, sub_sub_sub_cancel_right]
  -- END PROOF

end LeanLibrary.ExternalContraction

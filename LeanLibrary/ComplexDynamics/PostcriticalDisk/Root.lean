module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem inverse_root {c x : ℂ} {H : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ H unitBall) (h0 : H 0 = quadraticMap c x)
    (hn : ∀ z ∈ unitBall, H z - c ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G unitBall ∧ G 0 ^ 2 = x^2 ∧
      ∀ z ∈ unitBall, quadraticMap c (G z) = H z := by
  -- BEGIN PROOF
  have ha' : AnalyticOnNhd ℂ (fun z => H z - c) unitBall :=
    fun z hz => (ha z hz).sub analyticAt_const
  obtain ⟨G, hc, he⟩ := root_continuous ha' hn disk_simply_connected
  refine ⟨G, root_analytic ha' hn hc he, ?_, ?_⟩
  · have hz : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
    rw [he 0 hz, h0, quadraticMap_def, add_sub_cancel_right]
  · intro z hz
    rw [quadraticMap_def, he z hz, sub_add_cancel]
  -- END PROOF

end LeanLibrary.PostcriticalDisk

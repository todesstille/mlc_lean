module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem inverse_step {c x : ℂ} {n : ℕ} {R : ℝ} {H F : ℂ → ℂ}
    (h : DiskInverse c (quadraticMap c x) n R H) (ha : AnalyticOnNhd ℂ F unitBall)
    (h0 : F 0 = x) (he : ∀ z ∈ unitBall, quadraticMap c (F z) = H z) :
    DiskInverse c x (n+1) R F := by
  -- BEGIN PROOF
  refine ⟨ha, h0, ?_⟩
  intro z hz
  simp only [iterate_succ_apply, he z hz, h.identity z hz]
  -- END PROOF

end LeanLibrary.PostcriticalDisk

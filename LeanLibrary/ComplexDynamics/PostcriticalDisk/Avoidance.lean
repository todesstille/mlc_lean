module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem avoids_value {c x : ℂ} {n : ℕ} {R : ℝ} {H : ℂ → ℂ}
    (hf : freeDisk c ((quadraticMap c)^[n] x) R)
    (hi : ∀ z ∈ unitBall, (quadraticMap c)^[n] (H z) ∈ ball ((quadraticMap c)^[n] x) R) :
    ∀ z ∈ unitBall, H z - c ≠ 0 := by
  -- BEGIN PROOF
  intro z hz h0
  have he := sub_eq_zero.mp h0
  exact hf n (he ▸ hi z hz)
  -- END PROOF

end LeanLibrary.PostcriticalDisk

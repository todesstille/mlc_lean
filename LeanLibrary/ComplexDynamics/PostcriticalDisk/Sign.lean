module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem choose_inverse {c x : ℂ} {G H : ℂ → ℂ} (ha : AnalyticOnNhd ℂ G unitBall)
    (h0 : G 0 ^ 2 = x^2) (he : ∀ z ∈ unitBall, quadraticMap c (G z) = H z) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F unitBall ∧ F 0 = x ∧
      ∀ z ∈ unitBall, quadraticMap c (F z) = H z := by
  -- BEGIN PROOF
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with hp | hn
  · exact ⟨G, ha, hp, he⟩
  · refine ⟨fun z => -G z, fun z hz => (ha z hz).neg, ?_, ?_⟩
    · change -G 0 = x
      rw [hn, neg_neg]
    · intro z hz
      simpa only [quadraticMap_def, neg_sq] using he z hz
  -- END PROOF

end LeanLibrary.PostcriticalDisk

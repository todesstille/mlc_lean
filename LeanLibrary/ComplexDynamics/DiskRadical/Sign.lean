module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem normalize_root {g F : ℂ → ℂ} (h : realStart (g 0))
    (hf : AnalyticOnNhd ℂ F unitBall) (he : ∀ z ∈ unitBall, F z ^ 2 = g z)
    (hs : ∀ w : ℂ, realStart (w^2) → realStart w ∨ realStart (-w)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G unitBall ∧ realStart (G 0) ∧
      ∀ z ∈ unitBall, G z ^ 2 = g z := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := by simp [unitBall]
  have hstart : realStart (F 0 ^ 2) := (he 0 hz).symm ▸ h
  rcases hs (F 0) hstart with hpos | hneg
  · exact ⟨F, hf, hpos, he⟩
  · refine ⟨fun z ↦ -F z, fun z hz' ↦ (hf z hz').fun_neg, hneg, ?_⟩
    intro z hz'
    simpa only [neg_sq] using he z hz'
  -- END PROOF

end LeanLibrary.DiskRadical

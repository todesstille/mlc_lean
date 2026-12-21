module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem root_continuous {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitBall)
    (hn : ∀ z ∈ unitBall, g z ≠ 0) (hd : IsSimplyConnected unitBall) :
    ∃ F : ℂ → ℂ, ContinuousOn F unitBall ∧ ∀ z ∈ unitBall, F z ^ 2 = g z := by
  -- BEGIN PROOF
  have hn' : 0 ∉ g '' unitBall := by
    rintro ⟨z, hz, he⟩
    exact hn z hz he
  obtain ⟨F, hc, he⟩ := Complex.exists_continuousOn_pow_eq hd isOpen_ball
    ha.continuousOn hn' (n := 2) (by decide)
  exact ⟨F, hc, fun z _ ↦ he z⟩
  -- END PROOF

end LeanLibrary.DiskRadical

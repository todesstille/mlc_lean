module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem root_near {g F : ℂ → ℂ} {z : ℂ} (hz : z ∈ unitBall) (hn : g z ≠ 0)
    (hc : ContinuousOn F unitBall) (he : ∀ w ∈ unitBall, F w ^ 2 = g w) :
    ContinuousAt F z ∧ F z + F z ≠ 0 ∧
    ∀ᶠ w in 𝓝 z, w ∈ unitBall ∧ F w + F z ≠ 0 := by
  -- BEGIN PROOF
  have ho : IsOpen unitBall := isOpen_ball
  have hc' := hc.continuousAt (ho.mem_nhds hz)
  have hn' : F z ≠ 0 := by
    intro hzero
    apply hn
    rw [← he z hz, hzero]
    norm_num
  have hs : F z + F z ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) hn'
  have ha : ContinuousAt (fun w ↦ F w + F z) z := hc'.add continuousAt_const
  exact ⟨hc', hs, (ho.eventually_mem hz).and (ha.eventually_ne hs)⟩
  -- END PROOF

end LeanLibrary.DiskRadical

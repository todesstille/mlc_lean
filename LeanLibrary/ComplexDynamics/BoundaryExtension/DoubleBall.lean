module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem double_ball {l : ℂ} {F g : ℂ → ℂ}
    (ha : AnalyticAt ℂ F l) (he : ∀ᶠ u in 𝓝 l, u ∈ disk → F u = g u) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ F (ball l (2*r)) ∧ EqOn F g (ball l (2*r) ∩ disk) := by
  -- BEGIN PROOF
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and he)
  refine ⟨R / 2, div_pos hR zero_lt_two, ?_, ?_⟩
  · rw [show 2 * (R / 2) = R by ring]
    exact fun u hu => (hball hu).1
  · rw [show 2 * (R / 2) = R by ring]
    exact fun _ hu => (hball hu.1).2 hu.2
  -- END PROOF

end LeanLibrary.BoundaryExtension

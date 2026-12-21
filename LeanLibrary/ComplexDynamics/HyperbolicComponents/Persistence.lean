module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem attracting_branch {p : ℕ} {c z : ℂ} {x : ℂ → ℂ}
    (h : Attracts p c z) (hx : Satellite.Parent (family c p) z x)
    (ha : AnalyticAt ℂ (multiplier c p x) 0)
    (hex : ∀ᶠ w in 𝓝 ((0,z) : ℂ × ℂ), family c p w.1 w.2 = w.2 →
      minimalPeriod (quadraticMap (c + w.1)) w.2 = p) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Attracts p (c+t) (x t) := by
  -- BEGIN PROOF
  let graph (t : ℂ) : ℂ × ℂ := (t, x t)
  have hg : ContinuousAt graph 0 := continuousAt_id.prodMk hx.analytic.continuousAt
  have hg0 : graph 0 = (0, z) := by simp [graph, hx.value]
  have hlim : Tendsto graph (𝓝 0) (𝓝 (0, z)) := by
    simpa only [hg0] using hg.tendsto
  have hzero : ‖multiplier c p x 0‖ < 1 := by
    simpa only [value, multiplier, family, add_zero, hx.value] using h.attracting
  have hnorm : Tendsto (fun t => ‖multiplier c p x t‖) (𝓝 0)
      (𝓝 ‖multiplier c p x 0‖) := ha.continuousAt.tendsto.norm
  filter_upwards [hlim.eventually hex, hx.fixed,
    hnorm.eventually_lt tendsto_const_nhds hzero] with t hper hfix hatt
  exact ⟨h.pos, hper hfix, hatt⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents

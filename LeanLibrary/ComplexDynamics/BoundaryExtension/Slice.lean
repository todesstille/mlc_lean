module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem slice_ball {p : ℕ} {l : ℂ} {F : ℂ → ℂ}
    (ha : AnalyticAt ℂ F l)
    (h : ∀ᶠ u in 𝓝 l, u ∈ disk → F u ∈ locus p ∧ mu p (F u) = u) :
    ∃ r : ℝ, 0 < r ∧ ContinuousOn F (ball l r) ∧ MapsTo F (ball l r ∩ disk) (locus p) ∧
      ∀ u ∈ ball l r ∩ disk, mu p (F u) = u := by
  -- BEGIN PROOF
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and h)
  exact ⟨r, hr, fun u hu => (hball u hu).1.continuousAt.continuousWithinAt,
    fun u hu => ((hball u hu.1).2 hu.2).1, fun u hu => ((hball u hu.1).2 hu.2).2⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension

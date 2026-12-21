module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem satellite_captures {d q : ℕ} {c z : ℂ} {R : ℝ} {μ g : ℂ → ℂ}
    (hR : 0 < R) (hl : ∀ᶠ t in 𝓝 (0 : ℂ), g (μ t) = t)
    (hs : ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), w.1 ≠ c → w.2 ∈ closedBall z R →
      minimalPeriod (quadraticMap w.1) w.2 = d*q → value (d*q) w = μ (w.1 - c)) :
    ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), w.1 ≠ c →
      minimalPeriod (quadraticMap w.1) w.2 = d*q → c + g (value (d*q) w) = w.1 := by
  -- BEGIN PROOF
  have htend : Tendsto (fun w : ℂ × ℂ ↦ w.1 - c) (𝓝 (c,z)) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℂ × ℂ ↦ w.1 - c) (c,z) :=
      continuous_fst.continuousAt.sub continuousAt_const
    simpa only [sub_self] using hc.tendsto
  have hins : ∀ᶠ w : ℂ × ℂ in 𝓝 (c,z), w.2 ∈ closedBall z R :=
    (continuous_snd.continuousAt.tendsto (x := (c,z))).eventually (closedBall_mem_nhds z hR)
  have he : ∀ᶠ w : ℂ × ℂ in 𝓝 (c,z), g (μ (w.1 - c)) = w.1 - c := htend.eventually hl
  filter_upwards [he, hins, hs] with w hw hwin hval
  intro hne hper
  rw [hval hne hwin hper, hw, add_comm c (w.1 - c), sub_add_cancel]
  -- END PROOF

end LeanLibrary.BoundaryExtension

module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem outer_subset {p : ℕ} {z : ℕ → ℂ} (r : ℕ → ℝ) {B : Set ℂ} {R : ℝ}
    (hb : IsCompact B) (ha : B ⊆ (poles p z)ᶜ) (hi : B ⊆ closedBall 0 R) :
    ∀ᶠ s in 𝓝 (0 : ℝ), B ⊆ cut p z r R s := by
  -- BEGIN PROOF
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ∈ (↑(Finset.range p) : Set ℕ),
      ball (z i) (s * r i) ⊆ Bᶜ := by
    rw [Filter.eventually_all_finite (Finset.range p).finite_toSet]
    intro i hii
    have hzi : z i ∈ Bᶜ := fun h => (ha h) ⟨i, hii, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hb.isClosed.isOpen_compl (z i) hzi
    have hcont : ContinuousAt (fun s : ℝ => s * r i) 0 :=
      (continuous_id.mul continuous_const).continuousAt
    have hlim : Tendsto (fun s : ℝ => s * r i) (𝓝 0) (𝓝 0) := by
      simpa only [zero_mul] using hcont.tendsto
    exact (hlim.eventually_lt tendsto_const_nhds hε).mono fun s hs =>
      (ball_subset_ball hs.le).trans hball
  filter_upwards [hall] with s hs
  intro w hw
  refine ⟨hi hw, ?_⟩
  intro hhole
  obtain ⟨i, hii, hball⟩ := mem_iUnion₂.mp hhole
  exact hs i hii hball hw
  -- END PROOF

end LeanLibrary.MultiplierRegularity

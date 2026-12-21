module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem exclude_short_return {f : Family} {c : ℂ} {a : ℂ → ℂ} {n : ℕ}
    (ha : Parent f c a)
    (hgraph : ∃ b : ℂ → ℂ, ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ),
      (f p.1)^[n] p.2 = p.2 ↔ b p.1 = p.2) :
    ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ), (f p.1)^[n] p.2 = p.2 → p.2 = a p.1 := by
  -- BEGIN PROOF
  obtain ⟨b, hb⟩ := hgraph
  have ha0 : Tendsto a (𝓝 0) (𝓝 c) := by
    rw [← ha.value]
    exact ha.analytic.continuousAt
  have hpair : Tendsto (fun t ↦ (t, a t)) (𝓝 0) (𝓝 (0, c)) :=
    tendsto_id.prodMk_nhds ha0
  have hba : ∀ᶠ t in 𝓝 0, b t = a t := by
    filter_upwards [hpair.eventually hb, ha.fixed] with t ht hfixed
    have hpt : IsFixedPt (f t) (a t) := hfixed
    exact ht.mp (hpt.iterate n)
  have hfst : Tendsto Prod.fst (𝓝 ((0, c) : ℂ × ℂ)) (𝓝 0) :=
    continuous_fst.continuousAt
  filter_upwards [hb, hfst.eventually hba] with p hp hba'
  intro hfixed
  exact (hp.mp hfixed).symm.trans hba'
  -- END PROOF

end LeanLibrary.Satellite

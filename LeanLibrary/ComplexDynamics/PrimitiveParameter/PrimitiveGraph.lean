module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem primitive_graph {c a : ℂ} {p : ℕ} {f b : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hv : f a = 0)
    (he : ∀ᶠ z in 𝓝 a, family c p (f z) z = z)
    (hu : ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p w.1 w.2 = w.2 ↔ f w.2 = w.1)
    (hex : ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p w.1 w.2 = w.2 →
      minimalPeriod (quadraticMap (c + w.1)) w.2 = p)
    (hb : Coordinate (fun z => movingMultiplier c p (f z,z)) a b)
    (h1 : movingMultiplier c p (f a,a) = 1) :
    Parametrizes c a p 1 (f ∘ b) b := by
  -- BEGIN PROOF
  let M : ℂ → ℂ := fun z ↦ movingMultiplier c p (f z, z)
  have hM : M a = 1 := h1
  have hb₁ : b 1 = a := by
    rw [← hM]
    exact hb.left.self_of_nhds
  have hba : AnalyticAt ℂ b 1 := hM ▸ hb.inverse
  have hbt : Tendsto b (𝓝 1) (𝓝 a) := by
    simpa only [hb₁] using hba.continuousAt.tendsto
  refine ⟨hf.comp_of_eq hba hb₁, hba, ?_, hb₁, ?_, ?_⟩
  · exact (congrArg f hb₁).trans hv
  · have hft : Tendsto f (𝓝 a) (𝓝 0) := by
      simpa only [hv] using hf.continuousAt.tendsto
    have hpair : Tendsto (fun v ↦ (f (b v), b v)) (𝓝 1) (𝓝 (0, a)) :=
      (hft.comp hbt).prodMk_nhds hbt
    have hr : ∀ᶠ v in 𝓝 1, M (b v) = v := hM ▸ hb.right
    filter_upwards [hbt.eventually he, hpair.eventually hex, hr] with v hfixed hperiod hmult
    exact ⟨hperiod hfixed, hmult⟩
  · have hsnd : Tendsto Prod.snd (𝓝 ((0, a) : ℂ × ℂ)) (𝓝 a) :=
      continuous_snd.continuousAt
    have hl : ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), b (M w.2) = w.2 :=
      hsnd.eventually hb.left
    filter_upwards [hu, hl] with w hw hleft
    intro hfixed
    have hparam := hw.mp hfixed
    have hmult : M w.2 = movingMultiplier c p w :=
      congrArg (movingMultiplier c p) (Prod.ext hparam rfl)
    rw [← hmult]
    exact ⟨(congrArg f hleft).trans hparam, hleft⟩
  -- END PROOF

end LeanLibrary.PrimitiveParameter

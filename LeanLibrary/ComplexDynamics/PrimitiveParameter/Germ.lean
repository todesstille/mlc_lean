module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem parametrization_unique {c a L : ℂ} {p : ℕ} {g b g' b' : ℂ → ℂ}
    (h : Parametrizes c a p L g b) (h' : Parametrizes c a p L g' b') :
    g =ᶠ[𝓝 L] g' ∧ b =ᶠ[𝓝 L] b' := by
  -- BEGIN PROOF
  have hpair : Tendsto (fun l ↦ (g' l, b' l)) (𝓝 L) (𝓝 (0, a)) := by
    simpa only [h'.base, h'.value] using
      (h'.param.continuousAt.prodMk h'.point.continuousAt).tendsto
  have heq : ∀ᶠ l in 𝓝 L, g l = g' l ∧ b l = b' l := by
    filter_upwards [hpair.eventually h.unique, h'.realizes] with l hu hl
    have hfixed : family c p (g' l) (b' l) = b' l := by
      change (quadraticMap (c + g' l))^[p] (b' l) = b' l
      rw [← hl.1]
      exact iterate_minimalPeriod
    have hm : movingMultiplier c p (g' l, b' l) = l := hl.2
    simpa only [hm] using hu hfixed
  exact ⟨heq.mono (fun _ hl ↦ hl.1), heq.mono (fun _ hl ↦ hl.2)⟩
  -- END PROOF

end LeanLibrary.PrimitiveParameter

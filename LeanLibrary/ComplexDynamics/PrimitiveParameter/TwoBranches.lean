module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem two_branches {c a : ℂ} {p : ℕ} {g b k l : ℂ → ℂ}
    (h : Parametrizes c a p 1 g b) (hk : k 1 = 0)
    (hl : Coordinate k 1 l) (he : ∀ᶠ v in 𝓝 (1 : ℂ), g v = k v ^ 2) :
    l 0 = 1 ∧ b (l 0) = a ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), minimalPeriod (quadraticMap (c + u^2)) (b (l u)) = p ∧
        deriv (family c p (u^2)) (b (l u)) = l u) ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℂ), b (l u) ≠ b (l (-u))) := by
  -- BEGIN PROOF
  have hl0 : l 0 = 1 := by
    rw [← hk]
    exact hl.left.self_of_nhds
  have hla : AnalyticAt ℂ l 0 := hk ▸ hl.inverse
  have hlt : Tendsto l (𝓝 0) (𝓝 1) := by
    simpa only [hl0] using hla.continuousAt.tendsto
  have hr : ∀ᶠ u in 𝓝 (0 : ℂ), k (l u) = u := hk ▸ hl.right
  have hreal : ∀ᶠ u in 𝓝 (0 : ℂ),
      minimalPeriod (quadraticMap (c + u^2)) (b (l u)) = p ∧
        deriv (family c p (u^2)) (b (l u)) = l u := by
    filter_upwards [hlt.eventually h.realizes, hlt.eventually he, hr] with u hu heu hru
    have hgu : g (l u) = u^2 := heu.trans (congrArg (fun z : ℂ ↦ z^2) hru)
    rwa [hgu] at hu
  refine ⟨hl0, (congrArg b hl0).trans h.value, hreal, ?_⟩
  have hneg : Tendsto (fun u : ℂ ↦ -u) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
  have hne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 := self_mem_nhdsWithin
  filter_upwards [(hreal.and hr).filter_mono nhdsWithin_le_nhds,
    (hneg.eventually (hreal.and hr)).filter_mono nhdsWithin_le_nhds, hne]
    with u ⟨hu, hru⟩ ⟨hnu, hrnu⟩ hu0
  intro hpoint
  have hmul := hu.2
  have hmulneg := hnu.2
  rw [hpoint] at hmul
  rw [neg_sq] at hmulneg
  have heq : u = -u := hru.symm.trans ((congrArg k (hmul.symm.trans hmulneg)).trans hrnu)
  exact hu0 (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp heq))
  -- END PROOF

end LeanLibrary.PrimitiveParameter

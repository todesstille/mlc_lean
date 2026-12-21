module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem branches_exhaust {c a : ℂ} {p : ℕ} {g b k l : ℂ → ℂ}
    (h : Parametrizes c a p 1 g b) (hl : Coordinate k 1 l)
    (he : ∀ᶠ v in 𝓝 (1 : ℂ), g v = k v ^ 2)
    (hc : ContinuousAt (movingMultiplier c p) (0,a)) (h1 : movingMultiplier c p (0,a) = 1)
    (hb : ∀ᶠ u in 𝓝 (0 : ℂ), minimalPeriod (quadraticMap (c + u^2)) (b (l u)) = p ∧
        deriv (family c p (u^2)) (b (l u)) = l u) :
    ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p (w.1^2) w.2 = w.2 ↔
      w.2 = b (l w.1) ∨ w.2 = b (l (-w.1)) := by
  -- BEGIN PROOF
  let T (w : ℂ × ℂ) : ℂ × ℂ := (w.1 ^ 2, w.2)
  let m (w : ℂ × ℂ) := movingMultiplier c p (T w)
  have hfst : Tendsto (fun w : ℂ × ℂ => w.1) (𝓝 (0, a)) (𝓝 0) :=
    continuous_fst.continuousAt
  have hneg : Tendsto (fun w : ℂ × ℂ => -w.1) (𝓝 (0, a)) (𝓝 0) := by
    simpa only [neg_zero] using hfst.neg
  have hT : Tendsto T (𝓝 (0, a)) (𝓝 (0, a)) := by
    have hcont : ContinuousAt T (0, a) :=
      (continuous_fst.pow 2).continuousAt.prodMk continuous_snd.continuousAt
    have hT0 : T (0, a) = (0, a) := by simp [T]
    simpa only [hT0] using hcont.tendsto
  have hm : Tendsto m (𝓝 (0, a)) (𝓝 1) := by
    change Tendsto (movingMultiplier c p ∘ T) (𝓝 (0, a)) (𝓝 1)
    simpa only [h1] using hc.tendsto.comp hT
  filter_upwards [hT.eventually h.unique, hm.eventually he, hm.eventually hl.left,
    hfst.eventually hb, hneg.eventually hb] with w hunique hsq hinv hpos hneg'
  constructor
  · intro hw
    obtain ⟨hg, hb'⟩ := hunique hw
    have hor : k (m w) = w.1 ∨ k (m w) = -w.1 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.symm.trans hg)
    have hinv' : l (k (m w)) = m w := hinv
    have hb'' : w.2 = b (l (k (m w))) := by
      rw [hinv']
      exact hb'.symm
    rcases hor with hp | hn
    · exact Or.inl (hp ▸ hb'')
    · exact Or.inr (hn ▸ hb'')
  · rintro (hw | hw)
    · rw [hw]
      change (quadraticMap (c + w.1 ^ 2))^[p] (b (l w.1)) = b (l w.1)
      rw [← hpos.1]
      exact Function.iterate_minimalPeriod
    · rw [hw]
      change (quadraticMap (c + w.1 ^ 2))^[p] (b (l (-w.1))) = b (l (-w.1))
      rw [← neg_sq w.1, ← hneg'.1]
      exact Function.iterate_minimalPeriod
  -- END PROOF

end LeanLibrary.PrimitiveParameter

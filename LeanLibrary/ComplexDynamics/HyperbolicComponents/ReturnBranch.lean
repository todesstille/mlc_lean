module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem return_branch {p : ℕ} {c z : ℂ}
    (hf : (quadraticMap c)^[p] z = z) (hn : value p (c,z) ≠ 1) :
    ∃ x : ℂ → ℂ, ContinuousAt x c ∧ x c = z ∧
      (∀ᶠ a in 𝓝 c, (quadraticMap a)^[p] (x a) = x a) ∧
      ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), (quadraticMap w.1)^[p] w.2 = w.2 → x w.1 = w.2 := by
  -- BEGIN PROOF
  have hfix : family c p 0 z = z := by simpa only [family, add_zero] using hf
  have hne : deriv (family c p 0) z ≠ 1 := by
    simpa only [family, add_zero, value] using hn
  obtain ⟨y, hy, huniq⟩ := Satellite.fixed_branch (analytic_family c p (0, z)) hfix hne
  have hshift : ContinuousAt (fun a : ℂ => a - c) c := continuousAt_id.sub continuousAt_const
  have hlim : Tendsto (fun a : ℂ => a - c) (𝓝 c) (𝓝 0) := by
    simpa only [sub_self] using hshift.tendsto
  let T (w : ℂ × ℂ) : ℂ × ℂ := (w.1 - c, w.2)
  have hT : ContinuousAt T (c, z) :=
    (continuous_fst.sub continuous_const).continuousAt.prodMk continuous_snd.continuousAt
  have hT0 : T (c, z) = (0, z) := by simp [T]
  have hTlim : Tendsto T (𝓝 (c, z)) (𝓝 (0, z)) := by
    simpa only [hT0] using hT.tendsto
  have hcancel (a : ℂ) : c + (a - c) = a := by ring
  refine ⟨fun a => y (a - c), ?_, ?_, ?_, ?_⟩
  · change ContinuousAt (y ∘ fun a => a - c) c
    exact hy.analytic.continuousAt.comp_of_eq hshift (sub_self c)
  · change y (c - c) = z
    rw [sub_self, hy.value]
  · filter_upwards [hlim.eventually hy.fixed] with a ha
    simpa only [family, hcancel] using ha
  · filter_upwards [hTlim.eventually huniq] with w hw
    change (family c p (w.1 - c) w.2 = w.2 ↔ y (w.1 - c) = w.2) at hw
    simpa only [family, hcancel] using hw.mp
  -- END PROOF

end LeanLibrary.HyperbolicComponents

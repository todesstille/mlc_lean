module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem exact_captures {p : ℕ} {c z l : ℂ} {g y : ℂ → ℂ}
    (h : Parametrizes c z p l g y) :
    ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), w.1 ≠ c →
      minimalPeriod (quadraticMap w.1) w.2 = p → c + g (value p w) = w.1 := by
  -- BEGIN PROOF
  have htrans : Continuous (fun w : ℂ × ℂ ↦ (w.1 - c, w.2)) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  have htend : Tendsto (fun w : ℂ × ℂ ↦ (w.1 - c, w.2)) (𝓝 (c,z)) (𝓝 (0,z)) := by
    simpa only [sub_self] using (htrans.continuousAt (x := (c,z))).tendsto
  filter_upwards [htend.eventually h.unique] with w hw
  intro _ hper
  have hret : family c p (w.1 - c) w.2 = w.2 := by
    rw [family, add_comm c (w.1 - c), sub_add_cancel, ← hper]
    exact iterate_minimalPeriod
  have hval : movingMultiplier c p (w.1 - c, w.2) = value p w := by
    simp only [movingMultiplier, family, value, add_comm c (w.1 - c), sub_add_cancel]
  have hparam := (hw hret).1
  change g (movingMultiplier c p (w.1 - c, w.2)) = w.1 - c at hparam
  rw [hval] at hparam
  rw [hparam, add_comm c (w.1 - c), sub_add_cancel]
  -- END PROOF

end LeanLibrary.BoundaryExtension

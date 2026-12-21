module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem no_foreign_periods {c a : ℂ} {p : ℕ}
    (hp : minimalPeriod (quadraticMap c) a = p)
    (hf : ∀ j : ℕ, ContinuousAt (uncurry (family c j)) (0, a)) (N : ℕ) :
    ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), ∀ j ≤ N,
      (quadraticMap (c + w.1))^[j] w.2 = w.2 → p ∣ j := by
  -- BEGIN PROOF
  change ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), ∀ j ∈ Iic N,
    (quadraticMap (c + w.1))^[j] w.2 = w.2 → p ∣ j
  rw [Filter.eventually_all_finite (Set.finite_Iic N)]
  intro j _
  by_cases hj : p ∣ j
  · exact Eventually.of_forall fun _ _ => hj
  · have hnot : (quadraticMap c)^[j] a ≠ a := by
      intro heq
      exact hj (hp ▸ (show IsPeriodicPt (quadraticMap c) j a from heq).minimalPeriod_dvd)
    have hcont : ContinuousAt (fun w : ℂ × ℂ => uncurry (family c j) w - w.2) (0, a) :=
      (hf j).sub continuous_snd.continuousAt
    have hcenter : uncurry (family c j) (0, a) - a ≠ 0 := by
      simpa only [uncurry, family, add_zero, sub_ne_zero] using hnot
    exact (hcont.eventually_ne hcenter).mono fun w hw heq => False.elim (hw (sub_eq_zero.mpr heq))
  -- END PROOF

end LeanLibrary.QuadraticContact

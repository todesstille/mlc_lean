module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem exact_period_near {c a : ℂ} {p : ℕ}
    (hp : 0 < p) (hper : minimalPeriod (quadraticMap c) a = p) :
    ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p w.1 w.2 = w.2 →
      minimalPeriod (quadraticMap (c + w.1)) w.2 = p := by
  -- BEGIN PROOF
  filter_upwards [no_foreign_periods hper (fun j ↦ (analytic_family c j (0, a)).continuousAt) p]
    with w hw
  intro hfixed
  have hpt : IsPeriodicPt (quadraticMap (c + w.1)) p w.2 := hfixed
  have hle := hpt.minimalPeriod_le hp
  have hdvd := hw _ hle iterate_minimalPeriod
  exact hle.antisymm (Nat.le_of_dvd (hpt.minimalPeriod_pos hp) hdvd)
  -- END PROOF

end LeanLibrary.PrimitiveParameter

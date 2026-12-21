module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem parameter_graph {c a : ℂ} {p : ℕ} {x g : ℂ → ℂ}
    (hx : Satellite.Parent (family c p) a x)
    (hu : ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), family c p w.1 w.2 = w.2 ↔ x w.1 = w.2)
    (hg : Coordinate (multiplier c p x) 0 g) :
    let L := multiplier c p x 0
    AnalyticAt ℂ (fun l => x (g l)) L ∧ g L = 0 ∧ x (g L) = a ∧
      (∀ᶠ l in 𝓝 L, family c p (g l) (x (g l)) = x (g l) ∧
        deriv (family c p (g l)) (x (g l)) = l) ∧
      ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), family c p w.1 w.2 = w.2 →
        g (deriv (family c p w.1) w.2) = w.1 ∧ x (g (deriv (family c p w.1) w.2)) = w.2 := by
  -- BEGIN PROOF
  dsimp only
  let L := multiplier c p x 0
  have hg0 : g L = 0 := hg.left.self_of_nhds
  have hx0 : x (g L) = a := by rw [hg0, hx.value]
  have hgt : Tendsto g (𝓝 L) (𝓝 0) := by
    rw [← hg0]
    exact hg.inverse.continuousAt
  refine ⟨hx.analytic.comp_of_eq hg.inverse hg0, hg0, hx0, ?_, ?_⟩
  · filter_upwards [hgt.eventually hx.fixed, hg.right] with l hl hr
    exact ⟨hl, hr⟩
  · have hfst : Tendsto Prod.fst (𝓝 ((0, a) : ℂ × ℂ)) (𝓝 0) :=
      continuous_fst.continuousAt
    have hleft : ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), g (multiplier c p x w.1) = w.1 :=
      hfst.eventually hg.left
    filter_upwards [hu, hleft] with w hw hgleft
    intro hfixed
    have hpoint := hw.mp hfixed
    have hmult : deriv (family c p w.1) w.2 = multiplier c p x w.1 :=
      congrArg (deriv (family c p w.1)) hpoint.symm
    rw [hmult]
    exact ⟨hgleft, (congrArg x hgleft).trans hpoint⟩
  -- END PROOF

end LeanLibrary.MultiplierRegularity

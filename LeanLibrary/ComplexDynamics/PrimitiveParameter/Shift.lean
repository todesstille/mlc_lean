module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem shift_parent {c a : ℂ} {p j : ℕ} {x : ℂ → ℂ}
    (hx : Satellite.Parent (family c p) a x) (hj : (quadraticMap c)^[j] a = 0) :
    ∃ y : ℂ → ℂ, Satellite.Parent (family c p) 0 y ∧
      multiplier c p x =ᶠ[𝓝 0] multiplier c p y := by
  -- BEGIN PROOF
  let y (t : ℂ) := family c j t (x t)
  have han : AnalyticAt ℂ y 0 :=
    (analytic_family c j (0, x 0)).comp_of_eq (analyticAt_id.prod hx.analytic) rfl
  have hval : y 0 = 0 := by simpa [y, family, hx.value] using hj
  refine ⟨y, ⟨han, hval, hx.fixed.mono ?_⟩, hx.fixed.mono ?_⟩
  · intro t hfix
    have hperiod : IsPeriodicPt (quadraticMap (c + t)) p (x t) := hfix
    exact hperiod.apply_iterate j
  · intro t hfix
    have hperiod : IsPeriodicPt (quadraticMap (c + t)) p (x t) := hfix
    have hmult := Dynamics.periodicMultiplier_iterate_eq hperiod
      (fun _ _ => differentiableAt_quadraticMap (c + t) _) j
    simpa only [Dynamics.periodicMultiplier_def, multiplier, y, family] using hmult.symm
  -- END PROOF

end LeanLibrary.PrimitiveParameter

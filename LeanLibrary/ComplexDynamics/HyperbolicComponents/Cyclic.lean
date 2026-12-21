module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem same_value {p : ℕ} {c z w : ℂ} (hz : Attracts p c z)
    (hj : ∃ j < p, w = (quadraticMap c)^[j] z) :
    value p (c,z) = value p (c,w) := by
  -- BEGIN PROOF
  obtain ⟨j, _, rfl⟩ := hj
  have hperiod : IsPeriodicPt (quadraticMap c) p z :=
    hz.period ▸ isPeriodicPt_minimalPeriod (quadraticMap c) z
  have hvalue := Dynamics.periodicMultiplier_iterate_eq hperiod
    (fun _ _ => differentiableAt_quadraticMap c _) j
  simpa only [Dynamics.periodicMultiplier_def, value] using hvalue.symm
  -- END PROOF

end LeanLibrary.HyperbolicComponents

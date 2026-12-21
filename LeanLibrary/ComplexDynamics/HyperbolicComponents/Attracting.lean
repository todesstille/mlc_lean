module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem paper_attracting {p : ℕ} {c z : ℂ} (h : Attracts p c z) :
    Dynamics.IsAttractingPeriodicPt (quadraticMap c) p z := by
  -- BEGIN PROOF
  have hfix : (quadraticMap c)^[p] z = z := by
    rw [← h.period]
    exact Function.iterate_minimalPeriod
  exact ⟨h.pos, hfix, (differentiable_quadraticMap c).iterate p z, h.attracting⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents

module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem shift_sheet {p : ℕ} (hp : 0 < p) (b : ℂ) (j : ℕ) :
    MapsTo (shiftMark j) (sheet p b) (sheet p b) := by
  -- BEGIN PROOF
  rintro ⟨c, y⟩ hy
  obtain ⟨hregion, hper, hvalue⟩ := hy
  have hfix : (quadraticMap c)^[p] y = y := by
    change minimalPeriod (quadraticMap c) y = p at hper
    rw [← hper]
    exact iterate_minimalPeriod
  exact ⟨hregion, (cyclic_period hp hfix j).trans hper, by
    change value p (c, (quadraticMap c)^[j] y) ∈ disk
    rwa [cyclic_value hfix j]⟩
  -- END PROOF

end LeanLibrary.ComponentIntersections

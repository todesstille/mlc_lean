module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem same_exact_multiplier {p q : ℕ} {c z w : ℂ} (h : NeutralReturn p c z) (k : NeutralReturn q c w) :
    value (minimalPeriod (quadraticMap c) z) (c,z) =
    value (minimalPeriod (quadraticMap c) w) (c,w) := by
  -- BEGIN PROOF
  rw [same_minimal h k]
  obtain ⟨j, _, rfl⟩ := same_neutral_orbit h k
  exact cyclic_value iterate_minimalPeriod j
  -- END PROOF

end LeanLibrary.ComponentIntersections

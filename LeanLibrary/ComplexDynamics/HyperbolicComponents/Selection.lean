module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem mu_selected {p : ℕ} {c z : ℂ} (hz : Attracts p c z)
    (he : ∀ w, Attracts p c w → value p (c,z) = value p (c,w)) :
    mu p c = value p (c,z) := by
  -- BEGIN PROOF
  classical
  have h : ∃ w, Attracts p c w := ⟨z, hz⟩
  simpa only [mu, dite_eq_left h] using (he h.choose h.choose_spec).symm
  -- END PROOF

end LeanLibrary.HyperbolicComponents

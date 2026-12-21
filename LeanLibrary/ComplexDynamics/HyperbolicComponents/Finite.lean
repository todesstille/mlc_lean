module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem finite_fiber {p : ℕ} (hl : IsLocalHomeomorph (projection p))
    (hp : IsProperMap (projection p)) (l : disk) :
    (projection p ⁻¹' {l}).Finite := by
  -- BEGIN PROOF
  refine (hp.isCompact_preimage isCompact_singleton).finite
    (hl.isLocalHomeomorphOn.isDiscrete_of_image ((finite_singleton l).isDiscrete.mono ?_))
  rintro _ ⟨x, hx, rfl⟩
  exact hx
  -- END PROOF

end LeanLibrary.HyperbolicComponents

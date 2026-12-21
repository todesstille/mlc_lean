module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem covering_of_finite {p : ℕ} (hl : IsLocalHomeomorph (projection p))
    (hc : IsClosedMap (projection p)) (hf : ∀ l : disk, (projection p ⁻¹' {l}).Finite) :
    IsCoveringMap (projection p) := by
  -- BEGIN PROOF
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact hc.isCoveringMapOn_of_isLocalHomeomorphOn (fun l _ => hf l) hl.isLocalHomeomorphOn
  -- END PROOF

end LeanLibrary.HyperbolicComponents

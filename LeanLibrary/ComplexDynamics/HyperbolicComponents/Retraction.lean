module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem section_left {p : ℕ} {s : disk → locus p} {x : locus p}
    (h : IsCoveringMap (projection p)) (hc : Continuous s)
    (hx : s (projection p x) = x) (he : ∀ y, projection p (s y) = y) :
    ∀ z ∈ connectedComponent x, s (projection p z) = z := by
  -- BEGIN PROOF
  exact h.eqOn_of_comp_eqOn isPreconnected_connectedComponent
    (hc.comp h.isLocalHomeomorph.continuous).continuousOn continuous_id.continuousOn
    (fun z _ => he (projection p z)) mem_connectedComponent hx
  -- END PROOF

end LeanLibrary.HyperbolicComponents

module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem section_image {p : ℕ} {s : disk → locus p} {x : locus p}
    (hs : SimplyConnectedSpace disk) (hc : Continuous s) (hx : s (projection p x) = x) :
    ∀ y, s y ∈ connectedComponent x := by
  -- BEGIN PROOF
  letI : SimplyConnectedSpace disk := hs
  have hxrange : x ∈ Set.range s := ⟨projection p x, hx⟩
  exact fun y ↦ (isPreconnected_range hc).subset_connectedComponent hxrange (Set.mem_range_self y)
  -- END PROOF

end LeanLibrary.HyperbolicComponents

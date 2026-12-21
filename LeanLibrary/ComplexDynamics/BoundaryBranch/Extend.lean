module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Defs

public section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem propagate_germ {W U S : Set ℂ} {a : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticOnNhd ℂ g U)
    (hs : IsPreconnected S) (hi : S ⊆ W ∩ U) (ha : a ∈ S)
    (he : f =ᶠ[𝓝 a] g) : EqOn f g S := by
  -- BEGIN PROOF
  exact (hf.mono (hi.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono (hi.trans inter_subset_right)) hs ha he
  -- END PROOF

end LeanLibrary.BoundaryBranch

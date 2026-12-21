module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Defs

public section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem piece_near {W U : Set ℂ} {r : ℂ} (hj : joinedNear Wᶜ r) (hu : U ∈ 𝓝 r) :
    ∃ V : Set ℂ, W ∩ V ∈ 𝓝[W] r ∧ V ⊆ U ∧
      ∀ a ∈ W ∩ V, ∃ S : Set ℂ, IsPreconnected S ∧ W ∩ V ⊆ S ∧ S ⊆ W ∩ U := by
  -- BEGIN PROOF
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨ε, hε, hεR⟩ := hj R hR
  let V := ball r (min R ε)
  have hVR : V ⊆ ball r R := ball_subset_ball (min_le_left _ _)
  have hVε : V ⊆ ball r ε := ball_subset_ball (min_le_right _ _)
  have hV : V ∈ 𝓝[W] r := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r (lt_min hR hε))
  have hW : W ∈ 𝓝[W] r := self_mem_nhdsWithin
  have hsub : W ∩ V ⊆ cutDisk Wᶜ r ε :=
    fun _ hz => ⟨hVε hz.2, fun hn => hn hz.1⟩
  refine ⟨V, inter_mem hW hV, hVR.trans hRU, ?_⟩
  intro a ha
  refine ⟨connectedComponentIn (cutDisk Wᶜ r R) a, isPreconnected_connectedComponentIn,
    hsub.trans (hεR a (hsub ha)), ?_⟩
  intro z hz
  have hz' := connectedComponentIn_subset (cutDisk Wᶜ r R) a hz
  exact ⟨not_not.mp hz'.2, hRU hz'.1⟩
  -- END PROOF

end LeanLibrary.BoundaryBranch

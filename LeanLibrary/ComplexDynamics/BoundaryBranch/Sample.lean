module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Defs

public section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem sample_in_set {W V U : Set ℂ} {r : ℂ} {f g : ℂ → ℂ} {P : ℝ → ℂ}
    (ht : Tendsto P (𝓝[>] 0) (𝓝 r)) (hu : U ∈ 𝓝 r) (hv : W ∩ V ∈ 𝓝[W] r)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), P t ∈ W ∧ f (P t) = g (P t)) :
    ∃ a ∈ W ∩ V, a ∈ U ∧ f a = g a := by
  -- BEGIN PROOF
  have hW : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝[W] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, he.mono (fun _ hz => hz.1)⟩
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t ∈ W ∩ V ∧ P t ∈ U ∧ f (P t) = g (P t) := by
    filter_upwards [hW.eventually hv, ht.eventually hu, he] with t htV htU hEq
    exact ⟨htV, htU, hEq.2⟩
  obtain ⟨t, htV, htU, hEq⟩ := h.exists
  exact ⟨P t, htV, htU, hEq⟩
  -- END PROOF

end LeanLibrary.BoundaryBranch

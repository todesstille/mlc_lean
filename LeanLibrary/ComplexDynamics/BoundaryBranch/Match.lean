module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Defs

public section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem mark_along_path {p : ℕ} {W : Set ℂ} {r x : ℂ} {f g : ℂ → ℂ} {P Z : ℝ → ℂ}
    (hg : FixedMark p r x g) (ht : Tendsto P (𝓝[>] 0) (𝓝 r))
    (hz : Tendsto Z (𝓝[>] 0) (𝓝 x))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), P t ∈ W ∧ f (P t) = Z t)
    (hp : ∀ d ∈ W, IsPeriodicPt (quadraticMap d) p (f d)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), P t ∈ W ∧ f (P t) = g (P t) := by
  -- BEGIN PROOF
  filter_upwards [he, (ht.prodMk_nhds hz).eventually hg.unique] with t ht' hu
  refine ⟨ht'.1, ht'.2.trans (hu ?_).symm⟩
  rw [← ht'.2]
  exact (hp _ ht'.1).eq
  -- END PROOF

end LeanLibrary.BoundaryBranch

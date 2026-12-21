module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem both_edges {p q : ℕ} {a b c : ℂ} (h : Touch p q a b c)
    (hn : ¬ (p = q ∧ region p a = region q b))
    (hu : ∀ {i j : ℕ} {x y : ℂ}, c ∈ closure (region i x) → c ∈ region j y →
      i = j ∧ region i x = region j y) :
    c ∈ frontier (region p a) ∧ c ∈ frontier (region q b) := by
  -- BEGIN PROOF
  refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
  · intro hc
    obtain ⟨he, hr⟩ := hu h.2 (interior_subset hc)
    exact hn ⟨he.symm, hr.symm⟩
  · intro hc
    exact hn (hu h.1 (interior_subset hc))
  -- END PROOF

end LeanLibrary.ComponentIntersections

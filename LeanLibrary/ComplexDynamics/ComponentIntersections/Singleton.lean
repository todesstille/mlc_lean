module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem only_root {p q : ℕ} {a b : ℂ} {G : ℂ → ℂ} (c : ℂ)
    (h : Touch p q a b c)
    (hu : ∀ x, Touch p q a b x → G 1 = x) :
    closure (region p a) ∩ closure (region q b) = {G 1} := by
  -- BEGIN PROOF
  ext x
  constructor
  · intro hx
    exact Set.mem_singleton_iff.mpr (hu x hx).symm
  · intro hx
    rw [Set.mem_singleton_iff.mp hx, hu c h]
    exact h
  -- END PROOF

end LeanLibrary.ComponentIntersections

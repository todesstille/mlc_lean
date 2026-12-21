module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem three_labels {p q r d : ℕ} {l m n u : ℂ}
    (h : Label p d l u) (k : Label q d m u) (t : Label r d n u) :
    p = q ∨ p = r ∨ q = r := by
  -- BEGIN PROOF
  have hperiod {s : ℕ} {v : ℂ} (hs : Label s d v u) : s = d ∨ s = d * orderOf u := by
    rcases hs with ⟨he, _⟩ | ⟨_, j, _, he, hj⟩
    · exact Or.inl he
    · exact Or.inr (he.trans (congrArg (d * ·) hj.eq_orderOf))
  rcases hperiod h with hp | hp <;> rcases hperiod k with hq | hq <;>
    rcases hperiod t with hr | hr <;> omega
  -- END PROOF

end LeanLibrary.ComponentIntersections

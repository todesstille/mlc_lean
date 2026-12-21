module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem interior_agreement {p q : ℕ} {a b c : ℂ} (h : c ∈ closure (region p a)) (k : c ∈ region q b) :
    p = q ∧ region p a = region q b := by
  -- BEGIN PROOF
  have hcl : c ∈ closure (locus p) := closure_mono (connectedComponentIn_subset (locus p) a) h
  have hloc : c ∈ locus q := connectedComponentIn_subset (locus q) b k
  have hper : p = q :=
    period_separation hcl hloc (locus_open q) (fun _ _ _ hx hy ↦
      same_period hx hy
        (eq_iterate_of_isAttractingPeriodicPt_quadraticMap (paper_attracting hx) (paper_attracting hy)))
  subst q
  have hc : c ∈ region p a := by
    by_contra hn
    have hfront : c ∈ frontier (region p a) := ⟨h, fun hi ↦ hn (interior_subset hi)⟩
    exact (boundary_outside (locus_open p) hfront).2 hloc
  exact ⟨rfl, (connectedComponentIn_eq hc).trans (connectedComponentIn_eq k).symm⟩
  -- END PROOF

end LeanLibrary.ComponentIntersections

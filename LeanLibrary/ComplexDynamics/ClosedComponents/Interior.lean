module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem interior_parameter {p : ℕ} {b c l : ℂ} {F : ℂ → ℂ} (hp : 0 < p) (h : Extends p b F)
    (hc : c ∈ closure (region p b)) (hl : ‖l‖ < 1) (he : Realizes p c l) : F l = c := by
  -- BEGIN PROOF
  obtain ⟨z, hper, hval⟩ := he
  have ha : Attracts p c z := ⟨hp, hper, by rwa [hval]⟩
  have hregion : c ∈ region p b := by
    by_contra hn
    have hfront : c ∈ frontier (region p b) :=
      ⟨hc, fun hi ↦ hn (interior_subset hi)⟩
    exact (boundary_outside (locus_open p) hfront).2 ⟨z, ha⟩
  have hmu := (mu_eq ha).trans hval
  exact (congrArg F hmu).symm.trans (h.inside.left hregion)
  -- END PROOF

end LeanLibrary.ClosedComponents

module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem label_at_mark {p : ℕ} {c z l : ℂ} {F : ℂ → ℂ} (hs : Shape p c z l F)
    (he : value p (c,z) = l) :
    Label p (minimalPeriod (quadraticMap c) z) l
      (value (minimalPeriod (quadraticMap c) z) (c,z)) := by
  -- BEGIN PROOF
  rcases hs with ⟨hd, _, _⟩ | ⟨hl, hm, _⟩
  · rw [hd]
    exact Or.inl ⟨rfl, he.symm⟩
  · obtain ⟨d, q, _, hq, hp, hd, hr⟩ := hm
    rw [hd]
    exact Or.inr ⟨hl, q, hq, hp, hr⟩
  -- END PROOF

end LeanLibrary.ComponentIntersections

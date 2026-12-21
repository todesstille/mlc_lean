module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem transport_landing {p : ℕ} {a b c z w l u : ℂ}
    (hp : 0 < p) (hl : ‖l‖ = 1) (hu : ‖u‖ = 1)
    (h : Landing p a c z l) (k : Landing p b c w u)
    (hs : ∀ j, MapsTo (shiftMark j) (sheet p b) (sheet p b)) :
    Landing p b c z l := by
  -- BEGIN PROOF
  have hz : NeutralReturn p c z := ⟨hp, h.fixed, by rw [h.mult, hl]⟩
  have hw : NeutralReturn p c w := ⟨hp, k.fixed, by rw [k.mult, hu]⟩
  obtain ⟨j, _, hj⟩ := same_neutral_orbit hz hw
  have hcont : Continuous (shiftMark j) := continuous_fst.prodMk (joint_continuity j).1
  have hmark := (hs j).closure hcont k.mark
  change (c, (quadraticMap c)^[j] w) ∈ closure (sheet p b) at hmark
  rw [← hj] at hmark
  exact ⟨k.edge, hmark, h.fixed, h.mult⟩
  -- END PROOF

end LeanLibrary.ComponentIntersections

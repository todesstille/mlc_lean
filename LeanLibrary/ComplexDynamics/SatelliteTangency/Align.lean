module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem align_landing {p q : ℕ} {a b c z w l m : ℂ} (hp : 0 < p) (hq : 0 < q)
    (hl : ‖l‖ = 1) (hm : ‖m‖ = 1) (h : Landing p a c z l) (g : Landing q b c w m) :
    Landing q b c z m := by
  -- BEGIN PROOF
  have hz : NeutralReturn p c z := ⟨hp, h.fixed, by rw [h.mult, hl]⟩
  have hw : NeutralReturn q c w := ⟨hq, g.fixed, by rw [g.mult, hm]⟩
  obtain ⟨j, _, hj⟩ := same_neutral_orbit hz hw
  have hcont : Continuous (shiftMark j) := continuous_fst.prodMk (joint_continuity j).1
  have hmark := (shift_sheet hq b j).closure hcont g.mark
  change (c, (quadraticMap c)^[j] w) ∈ closure (sheet q b) at hmark
  rw [← hj] at hmark
  have hper : IsPeriodicPt (quadraticMap c) q w := g.fixed
  refine ⟨g.edge, hmark, ?_, ?_⟩
  · rw [hj]
    exact (hper.apply_iterate j).eq
  · rw [hj, cyclic_value g.fixed j]
    exact g.mult
  -- END PROOF

end LeanLibrary.SatelliteTangency

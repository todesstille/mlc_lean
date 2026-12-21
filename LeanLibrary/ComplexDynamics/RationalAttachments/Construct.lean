module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Defs

public section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem root_from_attachment {n d : ℕ} {a : ℂ} {S : Set ℂ} {F : ℂ → ℂ} {θ : ℚ}
    (hn : 0 < n) (h : Extends n a F) (ha : Attached n d a (rotation θ) S) :
    IsComponent (n*d) S ∧ IsSatelliteRoot n (region n a) S θ (F (rotation θ)) := by
  -- BEGIN PROOF
  obtain ⟨hl, hne⟩ := unit_root ha.2.1 ha.1
  obtain ⟨b, _, hb, hS, _, _⟩ := attached_intrinsic h hl ha
  have hl' : rotation θ ∈ closedDisk := by
    simpa only [closedDisk, mem_closedBall, dist_zero_right] using hl.le
  obtain ⟨z, hz, hv⟩ := (regular_except_one h hl' hne).2
  have hfix : IsPeriodicPt (quadraticMap (F (rotation θ))) n z := by
    rw [← hz]
    exact isPeriodicPt_minimalPeriod _ _
  have hmem : F (rotation θ) ∈ closure (region n a) ∩ closure S := by
    rw [attachment_intersection hn h ha]
    exact mem_singleton _
  exact ⟨⟨b, hb, hS⟩, hmem, z, ⟨hn, hfix, hz⟩, hv⟩
  -- END PROOF

end LeanLibrary.RationalAttachments

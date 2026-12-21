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

theorem cycle_iff {n : ℕ} {c : ℂ} {θ : ℚ} (hn : 0 < n) :
    (∃ z, IsCyclePt c n z ∧ Dynamics.periodicMultiplier (quadraticMap c) n z = rotation θ) ↔
      Realizes n c (rotation θ) := by
  -- BEGIN PROOF
  constructor
  · rintro ⟨z, ⟨_, _, hper⟩, hval⟩
    exact ⟨z, hper, hval⟩
  · rintro ⟨z, hper, hval⟩
    have hret : IsPeriodicPt (quadraticMap c) n z := by
      rw [← hper]
      exact isPeriodicPt_minimalPeriod (quadraticMap c) z
    exact ⟨z, ⟨hn, hret, hper⟩, hval⟩
  -- END PROOF

end LeanLibrary.RationalAttachments

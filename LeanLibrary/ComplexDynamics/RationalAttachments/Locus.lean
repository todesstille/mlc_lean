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

theorem locus_eq (n : ℕ) : hyperbolicOfPeriod n = locus n := by
  -- BEGIN PROOF
  ext c
  constructor
  · rintro ⟨z, ⟨hpos, _, hper⟩, hmult⟩
    exact ⟨z, hpos, hper, hmult⟩
  · rintro ⟨z, hz⟩
    have hret : IsPeriodicPt (quadraticMap c) n z := by
      rw [← hz.period]
      exact isPeriodicPt_minimalPeriod (quadraticMap c) z
    exact ⟨z, ⟨hz.pos, hret, hz.period⟩, hz.attracting⟩
  -- END PROOF

end LeanLibrary.RationalAttachments

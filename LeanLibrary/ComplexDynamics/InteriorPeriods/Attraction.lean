module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Defs

public section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem critical_limit {p : ℕ} {c : ℂ} (hc : c ∈ locus p) :
    ∃ z, minimalPeriod (quadraticMap c) z = p ∧
      Tendsto (fun i : ℕ => sample p i c) atTop (𝓝 z) := by
  -- BEGIN PROOF
  obtain ⟨z, hz⟩ := hc
  have ha := paper_attracting hz
  obtain ⟨j, _, hj⟩ := Dynamics.mem_cycleAttractingBasin_iff.mp
    (zero_mem_cycleAttractingBasin_quadraticMap ha)
  refine ⟨(quadraticMap c)^[j] z, (cyclic_period hz.pos ha.isPeriodicPt j).trans hz.period, ?_⟩
  simpa only [sample, Function.iterate_mul] using Dynamics.mem_attractingBasin_iff.mp hj
  -- END PROOF

end LeanLibrary.InteriorPeriods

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

theorem component_iff {n : ℕ} {H : Set ℂ} (h : hyperbolicOfPeriod n = locus n) :
    IsHypComponent n H ↔ IsComponent n H := by
  -- BEGIN PROOF
  simp only [IsHypComponent, IsComponent, region, h]
  -- END PROOF

end LeanLibrary.RationalAttachments

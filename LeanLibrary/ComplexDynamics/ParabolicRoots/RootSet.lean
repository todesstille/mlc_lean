module

public import LeanLibrary.ComplexDynamics.ParabolicRoots.Defs

public section

namespace LeanLibrary.ParabolicRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods
open LeanLibrary.HyperbolicBoundary

theorem root_enters_frontier {n : ℕ} {c : ℂ} (h : Parabolic n c) : c ∈ frontier mandelbrotSet := by
  -- BEGIN PROOF
  obtain ⟨p, k, z, hp, hk, _, hper, hr⟩ := h
  exact neutral_boundary hp (hr.norm'_eq_one hk.ne') ⟨z, hper, rfl⟩
  -- END PROOF

end LeanLibrary.ParabolicRoots

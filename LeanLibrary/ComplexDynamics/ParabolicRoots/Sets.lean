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

theorem component_from_rooted {n : ℕ} {S : Set ℂ} {c : ℂ} (h : Rooted n c S) :
    IsComponent n S ∧ c ∈ frontier S := by
  -- BEGIN PROOF
  obtain ⟨b, hb, hS, hc⟩ := rooted_boundary h
  exact ⟨⟨b, hb, hS⟩, hc⟩
  -- END PROOF

end LeanLibrary.ParabolicRoots

module

public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Defs

public section

namespace LeanLibrary.ParabolicPostclosure

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk

theorem no_critical_on_boundary {c a : ℂ} {m : ℕ} (h : UnitReturn c a m) : (0 : ℂ) ∉ juliaBoundary c := by
  -- BEGIN PROOF
  have hi : (0 : ℂ) ∈ interior (filled c) := by
    simpa only [Function.iterate_zero_apply] using (parabolic_critical h).1 0
  exact fun hb => hb.2 hi
  -- END PROOF

end LeanLibrary.ParabolicPostclosure

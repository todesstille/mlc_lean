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

theorem cycle_points_finite (c a : ℂ) (m : ℕ) : (cyclePoints c a m).Finite := by
  -- BEGIN PROOF
  exact (Set.finite_Iio m).image (fun i => (quadraticMap c)^[i] a)
  -- END PROOF

end LeanLibrary.ParabolicPostclosure

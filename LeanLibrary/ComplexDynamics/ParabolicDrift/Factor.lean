module

public import LeanLibrary.ComplexDynamics.ParabolicDrift.Defs

public section

namespace LeanLibrary.ParabolicDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure

theorem return_factor {z a w b : ℂ} {ν : ℕ} (he : w-z = (z-a)^(ν+1) * b) :
    w-a = (z-a) * (1+(z-a)^ν*b) := by
  -- BEGIN PROOF
  rw [pow_succ] at he
  linear_combination he
  -- END PROOF

end LeanLibrary.ParabolicDrift

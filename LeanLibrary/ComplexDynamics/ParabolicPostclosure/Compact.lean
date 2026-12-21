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

theorem phase_compact {f : ℂ → ℂ} {a : ℂ} {m k : ℕ} (hf : Continuous f) (hp : phase f a m k) :
    IsCompact (phaseCompact f a m k) := by
  -- BEGIN PROOF
  unfold phase at hp
  exact ((Set.finite_Iio k).image (fun i => f^[i] 0)).isCompact.union
    (finite_cycle_compact hf hp.isCompact_insert_range)
  -- END PROOF

end LeanLibrary.ParabolicPostclosure

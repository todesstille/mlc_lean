module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem critical_shift {h φ : ℂ → ℂ} (r : Represents h φ) (n : ℕ) :
    h^[n+1] (criticalPoint φ) = post h n := by
  -- BEGIN PROOF
  rw [Function.iterate_succ_apply, (simple_critical r).2.1, post]
  -- END PROOF

end LeanLibrary.CriticalOrbit

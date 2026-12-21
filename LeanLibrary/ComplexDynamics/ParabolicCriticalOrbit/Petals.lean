module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem return_petals {c a : ℂ} {m : ℕ} (h : UnitReturn c a m) :
    ∃ ν : ℕ, Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[m]) a ν := by
  -- BEGIN PROOF
  exact petal_number ⟨((differentiable_quadraticMap c).iterate m).analyticAt a,
    h.fixed, h.derivative⟩ (quadratic_iterate_not_id c a h.positive)
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit

module

public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Defs

public section

namespace LeanLibrary.IsolatedParabolicCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation

theorem cycle_return {c a : ℂ} {m : ℕ} (h : UnitReturn c a m) {b : ℂ} (hb : b ∈ cyclePoints c a m) :
    UnitReturn c b m := by
  -- BEGIN PROOF
  obtain ⟨i, _, rfl⟩ := hb
  refine ⟨h.positive, ?_, ?_⟩
  · rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, h.fixed]
  · have hm := Dynamics.periodicMultiplier_iterate_eq
      (show IsPeriodicPt (quadraticMap c) m a from h.fixed)
      (fun k _ => differentiableAt_quadraticMap c ((quadraticMap c)^[k] a)) i
    rw [Dynamics.periodicMultiplier_def, Dynamics.periodicMultiplier_def, h.derivative] at hm
    exact hm
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle

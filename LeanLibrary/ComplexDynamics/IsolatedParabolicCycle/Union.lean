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

theorem union_open (P : Set ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpen (isolatingUnion P r) ∧ P ⊆ isolatingUnion P r := by
  -- BEGIN PROOF
  unfold isolatingUnion
  exact ⟨isOpen_biUnion (fun _ _ => isOpen_ball),
    fun a ha => mem_iUnion₂.mpr ⟨a, ha, mem_ball_self hr⟩⟩
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle

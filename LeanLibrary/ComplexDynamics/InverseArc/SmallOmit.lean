module

public import LeanLibrary.ComplexDynamics.InverseArc.Defs

public section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

theorem half_omit {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1/2)) :
    z ∈ unitBall ∧ omitFactor z ≤ 8 := by
  -- BEGIN PROOF
  have hn : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
  refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
  have hbase : 1 / 2 ≤ 1 - ‖z‖ := by linarith
  have hden : 0 < (1 - ‖z‖)^2 := pow_pos (by linarith) 2
  have hsq : (1 / 2 : ℝ)^2 ≤ (1 - ‖z‖)^2 :=
    pow_le_pow_left₀ (by norm_num) hbase 2
  have hdiv : ‖z‖ / (1 - ‖z‖)^2 ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
  unfold omitFactor
  linarith
  -- END PROOF

end LeanLibrary.InverseArc

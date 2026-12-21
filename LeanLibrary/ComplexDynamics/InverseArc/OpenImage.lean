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

theorem branch_open {H : ℂ → ℂ} (ha : AnalyticOnNhd ℂ H unitBall)
    (hi : InjOn H unitBall) : IsOpen (H '' unitBall) := by
  -- BEGIN PROOF
  have hc : IsPreconnected unitBall := (convex_ball (0 : ℂ) 1).isPreconnected
  rcases ha.is_constant_or_isOpen hc with ⟨b, hb⟩ | ho
  · have hzero : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ unitBall := by
      change dist ((↑(1 / 2 : ℝ)) : ℂ) 0 < 1
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have he := hi hzero hhalf ((hb 0 hzero).trans (hb _ hhalf).symm)
    have hre := congrArg Complex.re he
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    norm_num at hre
  · exact ho _ subset_rfl isOpen_ball
  -- END PROOF

end LeanLibrary.InverseArc

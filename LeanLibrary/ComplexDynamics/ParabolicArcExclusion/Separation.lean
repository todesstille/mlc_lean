module

public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Defs

public section

namespace LeanLibrary.ParabolicArcExclusion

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
open LeanLibrary.InverseArc
open LeanLibrary.ThinArcLimit

theorem no_near_opposites {c : ℂ} (hz : (0 : ℂ) ∉ juliaBoundary c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ juliaBoundary c, ∀ y : ℂ,
      dist x y < r → quadraticMap c x = quadraticMap c y → x = y := by
  -- BEGIN PROOF
  have hc : IsClosed (juliaBoundary c) := isClosed_frontier
  have hn : (juliaBoundary c)ᶜ ∈ 𝓝 (0 : ℂ) := hc.isOpen_compl.mem_nhds hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, ?_⟩
  intro x hx y hdist he
  have hsq : x ^ 2 = y ^ 2 := by simpa only [quadraticMap_def, add_left_inj] using he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxy | hxy
  · exact hxy
  · have hxnorm : r ≤ ‖x‖ := by
      by_contra! h
      exact hball (by simpa only [mem_ball, dist_zero_right] using h) hx
    have hy : y = -x := by rw [hxy, neg_neg]
    rw [hy, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_two] at hdist
    linarith
  -- END PROOF

end LeanLibrary.ParabolicArcExclusion

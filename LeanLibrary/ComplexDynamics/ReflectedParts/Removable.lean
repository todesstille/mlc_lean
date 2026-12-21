module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem mirror_removable {G : ℂ → ℂ} {R : ℝ} (hr : 0 < R) (hc : ContinuousAt G 0)
    (hs : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → DifferentiableAt ℂ G z) :
    AnalyticOnNhd ℂ G (ball 0 R) := by
  -- BEGIN PROOF
  have hb : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) R :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hr)
  have hp : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ := self_mem_nhdsWithin
  have ha : AnalyticAt ℂ G 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc
    filter_upwards [hb, hp] with z hzb hzp
    exact hs z (by simpa only [mem_compl_iff, mem_singleton_iff] using hzp)
      (by simpa only [mem_ball, dist_zero_right] using hzb)
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases h : z = 0
  · subst z
    exact ha.differentiableAt
  · exact hs z h (by simpa only [mem_ball, dist_zero_right] using hz)
  -- END PROOF

end LeanLibrary.ReflectedParts

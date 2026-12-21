module

public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Defs

public section

namespace LeanLibrary.HighSeriesLimit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability

theorem high_continue {c : ℂ} {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitBall)
    (he : ∀ z ∈ seedDisk, g z ^ 2 = scaledRadicand c g z) :
    ∀ z ∈ unitBall, g z ^ 2 = scaledRadicand c g z := by
  -- BEGIN PROOF
  have hl : AnalyticOnNhd ℂ (fun z => g z ^ 2) unitBall := fun z hz => (ha z hz).fun_pow 2
  have hr : AnalyticOnNhd ℂ (scaledRadicand c g) unitBall := by
    intro z hz
    have hs : AnalyticAt ℂ (radiusStep c) z := by
      unfold radiusStep
      fun_prop
    have hc : AnalyticAt ℂ (fun u : ℂ => scaledParameter c * u ^ 2) z := by fun_prop
    exact ((ha (radiusStep c z) (scaled_disk c hz)).fun_comp_of_eq hs rfl).fun_sub hc
  have hconn : IsPreconnected unitBall := (convex_ball (0 : ℂ) 1).isPreconnected
  have hzero : (0 : ℂ) ∈ unitBall := by simp [unitBall]
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, z ∈ seedDisk := ball_mem_nhds _ (by norm_num)
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr hconn hzero (hnear.mono he)
  -- END PROOF

end LeanLibrary.HighSeriesLimit

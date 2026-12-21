module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem series_continue {c : ℂ} {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitBall)
    (he : ∀ z ∈ seedDisk, g z ^ 2 = g (z^2) - c*z^2) :
    ∀ z ∈ unitBall, g z ^ 2 = g (z^2) - c*z^2 := by
  -- BEGIN PROOF
  have hl : AnalyticOnNhd ℂ (fun z ↦ g z ^ 2) unitBall := fun z hz ↦ (ha z hz).fun_pow 2
  have hr : AnalyticOnNhd ℂ (fun z ↦ g (z ^ 2) - c * z ^ 2) unitBall := by
    intro z hz
    have hs : AnalyticAt ℂ (fun u : ℂ ↦ u ^ 2) z := by fun_prop
    have hc : AnalyticAt ℂ (fun u : ℂ ↦ c * u ^ 2) z := by fun_prop
    exact ((ha (z ^ 2) (disk_square hz)).fun_comp_of_eq hs rfl).fun_sub hc
  have hconn : IsPreconnected unitBall := (convex_ball (0 : ℂ) 1).isPreconnected
  have hzero : (0 : ℂ) ∈ unitBall := by simp [unitBall]
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, z ∈ seedDisk := ball_mem_nhds _ (by norm_num)
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr hconn hzero (hnear.mono he)
  -- END PROOF

end LeanLibrary.ExternalSeries

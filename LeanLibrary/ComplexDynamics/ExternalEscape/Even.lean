module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem even_analytic {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitBall)
    (hs : ∀ᶠ z : ℂ in 𝓝 0, g (-z) = g z) (hn : ∀ {z : ℂ}, -z ∈ unitBall ↔ z ∈ unitBall) :
    ∀ z ∈ unitBall, g (-z) = g z := by
  -- BEGIN PROOF
  have ha' : AnalyticOnNhd ℂ (fun z => g (-z)) unitBall := by
    intro z hz
    have hneg : AnalyticAt ℂ (fun w : ℂ => -w) z := analyticAt_id.neg
    exact (ha _ (hn.mpr hz)).comp (f := fun w : ℂ => -w) (x := z) hneg
  have hc : IsPreconnected unitBall := (convex_ball (0 : ℂ) 1).isPreconnected
  exact ha'.eqOn_of_preconnected_of_eventuallyEq ha hc (mem_ball_self zero_lt_one) hs
  -- END PROOF

end LeanLibrary.ExternalEscape

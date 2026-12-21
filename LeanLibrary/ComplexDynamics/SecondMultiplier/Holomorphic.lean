module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem second_analytic {h : ℂ → ℂ} (hh : h ∈ baseClass) :
    AnalyticOnNhd ℂ (second h) window := by
  -- BEGIN PROOF
  intro l hl
  have hs := source_data hh hl
  have hder := ((slope_control hh).analytic _ (ball_subset_closedBall hs.range)).deriv
  have hcomp : AnalyticAt ℂ (deriv (slopeMap h) ∘ source h) l :=
    hder.comp_of_eq hs.analytic rfl
  have han : AnalyticAt ℂ (fun u => 1 + u * source h u * deriv (slopeMap h) (source h u)) l :=
    analyticAt_const.fun_add ((analyticAt_id.fun_mul hs.analytic).fun_mul hcomp)
  have hnear : ∀ᶠ u in 𝓝 l, u ∈ window := isOpen_ball.mem_nhds hl
  exact han.congr (hnear.mono fun u hu => (second_identity hh hu).symm)
  -- END PROOF

end LeanLibrary.SecondMultiplier

module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Defs

public section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

theorem moving_joint {H : Family} {L : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Varies H L U) (ha : a ∈ U) :
    AnalyticAt ℂ (uncurry (moving H L)) (a,point H L a) := by
  -- BEGIN PROOF
  have hl := h.range ha
  have hs := source_data (h.base a ha) hl
  have he : L a * point H L a = source (H a) (L a) :=
    (sigma_germ hs (window_bounds hl).1).2
  have hm : (a, L a * point H L a) ∈ U ×ˢ ball (0 : ℂ) (1/2) := by
    refine ⟨ha, ?_⟩
    rw [he]
    exact ball_subset_ball (by norm_num [radius]) hs.range
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.1) (a, point H L a) :=
    (h.parameter a ha).comp analyticAt_fst
  have hp : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1, L p.1 * p.2)) (a, point H L a) :=
    analyticAt_fst.prod (hf.fun_mul analyticAt_snd)
  have hc := (h.joint _ hm).comp_of_eq hp rfl
  exact hc
  -- END PROOF

end LeanLibrary.MovingFixedPoint

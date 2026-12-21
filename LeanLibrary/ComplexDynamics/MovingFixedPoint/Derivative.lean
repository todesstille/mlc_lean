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

theorem along_graph {g : Family} {x : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ (uncurry g) (a,x a))
    (hx : AnalyticAt ℂ x a) :
    AnalyticAt ℂ (fun t => deriv (g t) (x t)) a := by
  -- BEGIN PROOF
  let graph : ℂ → ℂ × ℂ := fun t => (t, x t)
  have hgraph : AnalyticAt ℂ graph a := analyticAt_id.prod hx
  have hd : AnalyticAt ℂ (fun t => fderiv ℂ (uncurry g) (graph t) (0, 1)) a :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
      (hg.fderiv.comp_of_eq hgraph rfl)
  have hnear : ∀ᶠ p in 𝓝 (graph a), AnalyticAt ℂ (uncurry g) p := hg.eventually_analyticAt
  apply hd.congr
  filter_upwards [hgraph.continuousAt.eventually hnear] with t ht
  have hslice : HasDerivAt (Prod.mk t) ((0 : ℂ), (1 : ℂ)) (x t) :=
    (hasFDerivAt_prodMk_right t (x t)).hasDerivAt
  exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt (x t) hslice).deriv.symm
  -- END PROOF

end LeanLibrary.MovingFixedPoint

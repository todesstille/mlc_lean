module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Defs

public section

namespace LeanLibrary.CylinderProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem tau_analytic (a s : ℂ) : AnalyticOnNhd ℂ (tau a s) (regularSet a) := by
  -- BEGIN PROOF
  intro w hw
  have ha : AnalyticAt ℂ (factor a) w :=
    ((analyticAt_const (v := -kappa * a)).fun_mul analyticAt_id).cexp
  exact analyticAt_const.fun_div (analyticAt_const.fun_sub ha)
    (sub_ne_zero.mpr (Ne.symm (show factor a w ≠ 1 from hw)))
  -- END PROOF

end LeanLibrary.CylinderProjection

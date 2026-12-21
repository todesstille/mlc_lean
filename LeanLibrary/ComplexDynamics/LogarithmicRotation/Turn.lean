module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem turn_jet : AnalyticOnNhd ℂ turn univ ∧ turn 0 = 1 ∧ HasDerivAt turn kappa 0 := by
  -- BEGIN PROOF
  refine ⟨fun a _ => ?_, by simp [turn], ?_⟩
  · exact ((analyticAt_const (v := kappa)).fun_mul analyticAt_id).cexp
  · unfold turn
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul kappa).cexp
  -- END PROOF

end LeanLibrary.LogarithmicRotation

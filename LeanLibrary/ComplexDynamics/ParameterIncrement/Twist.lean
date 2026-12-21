module

public import LeanLibrary.ComplexDynamics.ParameterIncrement.Defs

public section

namespace LeanLibrary.ParameterIncrement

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
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds

theorem parameter_twist {h : ℂ → ℂ} (hh : h ∈ baseClass) {z a : ℂ} (hz : z ∈ localDisk)
    (ha : turn a ∈ window) : AnalyticAt ℂ (fun t => twist h (turn t) z) a := by
  -- BEGIN PROOF
  have hb : turn a * z ∈ ball (0 : ℂ) (1/2) :=
    ball_subset_ball (by norm_num [radius]) (scaled_local ha hz)
  have ht := (turn_jet.1 a (mem_univ a)).fun_mul (analyticAt_const (v := z))
  exact ((base_data hh).analytic _ hb).comp_of_eq ht rfl
  -- END PROOF

end LeanLibrary.ParameterIncrement

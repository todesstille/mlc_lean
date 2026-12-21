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

theorem moving_cofactor {h : ℂ → ℂ} {z a : ℂ} (hh : h ∈ baseClass) (ha : turn a ∈ window)
    (hz : z ≠ 0) (hn : z ≠ fixedPt h a)
    (hs : AnalyticAt ℂ (fixedPt h) a)
    (hg : AnalyticAt ℂ (fun t => twist h (turn t) z) a) :
    AnalyticAt ℂ (fun t => cofactor h (turn t) z) a := by
  -- BEGIN PROOF
  have hc : AnalyticAt ℂ (fun _ : ℂ => z) a := analyticAt_const
  have hden := hc.mul (hc.sub hs)
  have hne : z * (z - fixedPt h a) ≠ 0 := mul_ne_zero hz (sub_ne_zero.mpr hn)
  have hquot := (hg.sub hc).div hden hne
  have hturn : ContinuousAt turn a := (turn_jet.1 a (mem_univ a)).continuousAt
  have hwin : IsOpen window := isOpen_ball
  have hmem : ∀ᶠ t in 𝓝 a, turn t ∈ window := hturn (hwin.mem_nhds ha)
  apply hquot.congr
  filter_upwards [hmem, hden.continuousAt.eventually_ne hne] with t ht htne
  change (twist h (turn t) z - z) / (z * (z - fixedPt h t)) = cofactor h (turn t) z
  apply (div_eq_iff htne).mpr
  rw [(factor_data hh ht).identity z]
  change z + z * (z - fixedPt h t) * cofactor h (turn t) z - z =
    cofactor h (turn t) z * (z * (z - fixedPt h t))
  ring
  -- END PROOF

end LeanLibrary.ParameterIncrement

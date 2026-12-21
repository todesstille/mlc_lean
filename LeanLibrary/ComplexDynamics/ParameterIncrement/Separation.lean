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

theorem circle_separation {r : ℝ} (hr : ParamRange r) {h : ℂ → ℂ} (hh : h ∈ baseClass)
    {z a : ℂ} (hz : z ∈ sphere (0 : ℂ) circleR) (ha : a ∈ ball (0 : ℂ) r) :
    z ∈ localDisk ∧ z ≠ 0 ∧ z ≠ fixedPt h a := by
  -- BEGIN PROOF
  have hz' : ‖z‖ = circleR := by simpa only [mem_sphere, dist_zero_right] using hz
  have hc : 0 < circleR := by norm_num [circleR, radius]
  have hcr : circleR < radius / 4 := by norm_num [circleR, radius]
  have ha' : ‖a‖ < r := by simpa only [mem_ball, dist_zero_right] using ha
  have hf : ‖fixedPt h a‖ < ‖z‖ := by
    rw [hz']
    exact (point_size hr.toSmallAngles hh ha).2.trans_lt
      ((mul_lt_mul_of_pos_left ha' (by norm_num)).trans hr.separation)
  refine ⟨?_, norm_pos_iff.mp (by rwa [hz']), ?_⟩
  · simpa only [localDisk, mem_ball, dist_zero_right, hz'] using hcr
  · intro he
    exact hf.ne (congrArg norm he.symm)
  -- END PROOF

end LeanLibrary.ParameterIncrement

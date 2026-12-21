module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Defs

public section

namespace LeanLibrary.PeriodDrift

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
open LeanLibrary.QuadraticDisplacement

theorem half_alignment {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) (w : ℂ) :
    remote (nearby b n) n w = remote b n (halfShift b w) := by
  -- BEGIN PROOF
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (0 : ℝ) < 2*n+1 := by positivity
  have hd' : (2*(n : ℂ)+1) ≠ 0 := by exact_mod_cast hd.ne'
  unfold remote nearby halfShift
  push_cast
  field_simp [hb', hn', hd']
  ring
  -- END PROOF

end LeanLibrary.PeriodDrift

module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Defs

public section

namespace LeanLibrary.LiftIncrement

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

theorem from_angles {r : ℝ} {a : ℂ} {h : ℂ → ℂ} (hr : SmallAngles r)
    (hh : h ∈ baseClass) (ha : a ∈ ball (0 : ℂ) r) (hn : a ≠ 0) : Input h a := by
  -- BEGIN PROOF
  have hs := point_size hr hh ha
  exact ⟨hh, hn, (mem_ball_zero_iff.mp ha).le.trans hr.small, hr.range ha,
    by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 60)).mp hs.1,
    hs.2⟩
  -- END PROOF

end LeanLibrary.LiftIncrement

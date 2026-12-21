module

public import LeanLibrary.ComplexDynamics.FixedPointFactor.Defs

public section

namespace LeanLibrary.FixedPointFactor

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

theorem scaled_local {l z : ℂ} (hl : l ∈ window) (hz : z ∈ localDisk) :
    l*z ∈ ball (0 : ℂ) radius := by
  -- BEGIN PROOF
  have hz' : ‖z‖ < radius/4 := mem_ball_zero_iff.mp hz
  have hr : 0 < radius := by norm_num [radius]
  rw [mem_ball_zero_iff, norm_mul]
  have hb := mul_le_mul_of_nonneg_right (window_bounds hl).2.2.1 (norm_nonneg z)
  linarith
  -- END PROOF

end LeanLibrary.FixedPointFactor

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

theorem position_formula {h : ℂ → ℂ} {l : ℂ} (hf : FactorData h l)
    (hb : 3/16 ≤ ‖cofactor h l 0‖) :
    sigma h l = (1-l) / cofactor h l 0 := by
  -- BEGIN PROOF
  have hn : cofactor h l 0 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3 / 16).trans_le hb)
  apply (eq_div_iff hn).mpr
  linear_combination -hf.origin
  -- END PROOF

end LeanLibrary.FixedPointFactor

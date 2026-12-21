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

theorem origin_factor {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hl : l ∈ window) :
    1 - sigma h l * cofactor h l 0 = l := by
  -- BEGIN PROOF
  have hs := source_data hh hl
  have hn := (window_bounds hl).1
  have he := (sigma_germ hs hn).2
  have hd := sub_smul_dslope (slopeMap h) (source h l) 0
  rw [zero_sub, smul_eq_mul, (slope_analytic (base_data hh)).2, hs.value, ← he] at hd
  have hc : l * (1 - l⁻¹) = l - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hn]
  unfold cofactor
  rw [mul_zero, ← he]
  linear_combination l * hd + hc
  -- END PROOF

end LeanLibrary.FixedPointFactor

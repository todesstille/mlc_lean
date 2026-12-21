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

theorem factorization {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hl : l ∈ window) (z : ℂ) :
    twist h l z = z + z*(z-sigma h l)*cofactor h l z := by
  -- BEGIN PROOF
  have hs := source_data hh hl
  have hn := (window_bounds hl).1
  have hσ := (sigma_germ hs hn).2
  have hd := sub_smul_dslope (slopeMap h) (source h l) (l * z)
  rw [smul_eq_mul, hs.value] at hd
  have he : slopeMap h (l * z) =
      (l * z - l * sigma h l) * dslope (slopeMap h) (source h l) (l * z) + l⁻¹ := by
    rw [hσ, hd, sub_add_cancel]
  have hinv : l * l⁻¹ = 1 := mul_inv_cancel₀ hn
  rw [twist, ← slope_product (base_data hh) (l * z), he, cofactor]
  calc
    _ = l * l⁻¹ * z + z * (z - sigma h l) *
        (l ^ 2 * dslope (slopeMap h) (source h l) (l * z)) := by ring
    _ = _ := by rw [hinv, one_mul]
  -- END PROOF

end LeanLibrary.FixedPointFactor

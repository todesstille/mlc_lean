module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem second_formula {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hn : l ≠ 0)
    (hs : SourceData h l) (he : l * sigma h l = source h l) :
    second h l = 1 + l * source h l * deriv (slopeMap h) (source h l) := by
  -- BEGIN PROOF
  have b := base_data hh
  have hmem : source h l ∈ ball (0 : ℂ) (1 / 2) :=
    ball_subset_ball (by norm_num [radius]) hs.range
  have ha := b.analytic _ hmem
  have hd := product_derivative (slope_product b) ((slope_analytic b).1 _ hmem)
  have hformula := second_multiplier (z := sigma h l) hn
    (by rwa [he]) (by rw [he]; exact hs.value) (by rwa [he])
  rw [second, hformula, pow_two, mul_assoc l l (sigma h l), he]
  -- END PROOF

end LeanLibrary.FixedPointSplitting

module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem multiplier_error {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hl : l ∈ window) :
    second h l - (2-l) = l * (source h l * deriv (slopeMap h) (source h l) -
      slopeMap h (source h l) + slopeMap h 0) := by
  -- BEGIN PROOF
  rw [second_identity hh hl, (source_data hh hl).value, (slope_analytic (base_data hh)).2]
  field_simp [(window_bounds hl).1] <;> ring
  -- END PROOF

end LeanLibrary.SecondMultiplier

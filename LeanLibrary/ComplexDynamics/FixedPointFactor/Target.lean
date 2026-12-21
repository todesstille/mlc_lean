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

theorem target_factor {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hl : l ∈ window) :
    1 + sigma h l * cofactor h l (sigma h l) = second h l := by
  -- BEGIN PROOF
  have he := (sigma_germ (source_data hh hl) (window_bounds hl).1).2
  rw [cofactor, he, dslope_same, second_identity hh hl, ← he]
  ring
  -- END PROOF

end LeanLibrary.FixedPointFactor

module

public import LeanLibrary.ComplexDynamics.SectorReflection.Defs

public section

namespace LeanLibrary.SectorReflection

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
open scoped ComplexConjugate

theorem slope_mirror (f : ℂ → ℂ) (z w : ℂ) :
    slope (mirror f) (conj z) w = conj (slope f z (conj w)) := by
  -- BEGIN PROOF
  simp [slope_def_field, mirror, map_div₀, map_sub]
  -- END PROOF

end LeanLibrary.SectorReflection

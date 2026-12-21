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

theorem mirror_quadratic (hq : ∀ z : ℂ, conj (Qzero z) = Qzero (conj z)) : mirror Qzero = Qzero := by
  -- BEGIN PROOF
  funext z
  simpa only [mirror, conj_conj] using hq (conj z)
  -- END PROOF

end LeanLibrary.SectorReflection

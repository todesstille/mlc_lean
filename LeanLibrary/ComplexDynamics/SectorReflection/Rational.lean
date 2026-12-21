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

theorem rational_conj (z : ℂ) : conj (L z) = L (conj z) ∧ conj (model z) = model (conj z) ∧
    conj (Qzero z) = Qzero (conj z) := by
  -- BEGIN PROOF
  simp [L, model, Qzero, map_ofNat]
  -- END PROOF

end LeanLibrary.SectorReflection

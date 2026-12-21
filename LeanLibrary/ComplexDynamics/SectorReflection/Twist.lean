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

theorem mirror_twist (h : ℂ → ℂ) {a : ℂ} (ht : conj (turn a) = turn (angleMirror a)) :
    mirror (twist h (turn a)) = twist (mirror h) (turn (angleMirror a)) := by
  -- BEGIN PROOF
  funext z
  simp only [mirror, twist, ← ht, map_mul, Complex.conj_conj]
  -- END PROOF

end LeanLibrary.SectorReflection

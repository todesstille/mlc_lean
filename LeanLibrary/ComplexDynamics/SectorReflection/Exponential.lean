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

theorem mirror_rotation (a : ℂ) : conj (turn a) = turn (angleMirror a) := by
  -- BEGIN PROOF
  have hk : conj kappa = -kappa := by
    simp [kappa, map_mul, Complex.conj_I, map_ofNat]
  rw [turn, ← Complex.exp_conj, map_mul, hk, angleMirror, turn, neg_mul, mul_neg]
  -- END PROOF

end LeanLibrary.SectorReflection

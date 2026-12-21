module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem turn_of_beta {h : ℂ → ℂ} {a : ℂ} (hh : h ∈ baseClass) (ha : turn a ∈ window) (hk : kappa ≠ 0) :
    turn (beta h a) = second h (turn a) := by
  -- BEGIN PROOF
  change Complex.exp (kappa * (Complex.log (second h (turn a)) / kappa)) = _
  rw [mul_div_left_comm, div_self hk, mul_one]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (second_slit hh ha))
  -- END PROOF

end LeanLibrary.LogarithmicRotation

module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Defs

public section

namespace LeanLibrary.LiftIncrement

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
open LeanLibrary.FixedPointFactor

theorem log_inverse {m : ℂ} (hm : ‖m-1‖ < 1/2) : Complex.log m⁻¹ = -Complex.log m := by
  -- BEGIN PROOF
  have hre := Complex.re_le_norm (1-m)
  rw [norm_sub_rev (1 : ℂ) m, Complex.sub_re, Complex.one_re] at hre
  exact Complex.log_inv m (Complex.arg_lt_pi_iff.mpr (Or.inl (by linarith))).ne
  -- END PROOF

end LeanLibrary.LiftIncrement

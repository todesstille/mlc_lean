module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Defs

public section

namespace LeanLibrary.PoleAvoidance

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
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift

theorem logarithm_sheet {a w : ℂ} (ha : a ≠ 0) :
    ∃ n : ℤ, Complex.log (factor a w) / kappa = -a * (w - (n : ℂ)/a) := by
  -- BEGIN PROOF
  have he : Complex.exp (Complex.log (factor a w)) = Complex.exp (-kappa * a * w) :=
    Complex.exp_log (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  change Complex.log (factor a w) = -kappa * a * w + (n : ℂ) * kappa at hn
  refine ⟨n, ?_⟩
  rw [hn]
  field_simp [ha, kappa_size.2.2]
  ring
  -- END PROOF

end LeanLibrary.PoleAvoidance

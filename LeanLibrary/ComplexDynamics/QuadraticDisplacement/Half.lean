module

public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Defs

public section

namespace LeanLibrary.QuadraticDisplacement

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
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds

theorem half_not_period {a w : ℂ} (ha : a ≠ 0) : ¬∃ n : ℤ, halfShift a w = w + n/a := by
  -- BEGIN PROOF
  rintro ⟨n, hn⟩
  have he : (1 / 2 : ℂ) / a = (n : ℂ) / a := add_left_cancel hn
  have hn' : (1 / 2 : ℂ) = (n : ℂ) := (div_left_inj' ha).mp he
  have hz : (1 : ℂ) = 2 * (n : ℂ) := by
    rw [← hn']
    norm_num
  have hi : (1 : ℤ) = 2 * n := by exact_mod_cast hz
  omega
  -- END PROOF

end LeanLibrary.QuadraticDisplacement

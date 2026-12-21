module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Defs

public section

namespace LeanLibrary.PeriodDrift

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
open LeanLibrary.QuadraticDisplacement

theorem choose_period {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ b / (2 * n + 1) < ε := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := exists_nat_gt (b / ε)
  have hn₀ : (0 : ℝ) < n := (div_pos hb he).trans hn
  refine ⟨n, by exact_mod_cast hn₀, ?_⟩
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  apply (div_lt_iff₀ hden).2
  calc
    b < (n : ℝ) * ε := (div_lt_iff₀ he).1 hn
    _ ≤ ε * (2 * (n : ℝ) + 1) := by
      rw [mul_comm (n : ℝ) ε]
      exact mul_le_mul_of_nonneg_left (by linarith) he.le
  -- END PROOF

end LeanLibrary.PeriodDrift

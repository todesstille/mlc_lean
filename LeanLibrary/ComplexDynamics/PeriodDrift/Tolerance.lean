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

theorem select_gap {b C ε L : ℝ} (hb : 0 < b) (hc : 0 < C) (he : 0 < ε) (hl : 0 < L)
    (hchoose : ∀ t : ℝ, 0 < t → ∃ n : ℕ, 0 < n ∧ b / (2*n+1) < t)
    (hg : ∀ n : ℕ, 0 < n → 0 < nearby b n ∧ nearby b n < b ∧
      b - nearby b n = b / (2*n+1)) :
    ∃ n : ℕ, 0 < n ∧ 0 < nearby b n ∧ nearby b n < b ∧ b - nearby b n < ε ∧
      2 * (C * (b - nearby b n)) < L := by
  -- BEGIN PROOF
  have hp : 0 < 2 * C := by positivity
  obtain ⟨n, hn, hgap⟩ := hchoose (min ε (L / (2 * C)))
    (lt_min he (div_pos hl hp))
  obtain ⟨ha, hab, hvalue⟩ := hg n hn
  rw [← hvalue] at hgap
  have hsmall := (lt_div_iff₀ hp).mp (hgap.trans_le (min_le_right _ _))
  refine ⟨n, hn, ha, hab, hgap.trans_le (min_le_left _ _), ?_⟩
  convert hsmall using 1 <;> ring
  -- END PROOF

end LeanLibrary.PeriodDrift

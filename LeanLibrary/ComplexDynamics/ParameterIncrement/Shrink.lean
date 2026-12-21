module

public import LeanLibrary.ComplexDynamics.ParameterIncrement.Defs

public section

namespace LeanLibrary.ParameterIncrement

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

theorem param_exists (hr : ∃ r : ℝ, SmallAngles r) : ∃ r : ℝ, ParamRange r := by
  -- BEGIN PROOF
  obtain ⟨r₀, h₀⟩ := hr
  have hc : 0 < circleR := by norm_num [circleR, radius]
  let r := min r₀ (circleR / 120)
  have hr₀ : r ≤ r₀ := min_le_left _ _
  have hrCircle : r ≤ circleR / 120 := min_le_right _ _
  have hsub : ball (0 : ℂ) r ⊆ ball 0 r₀ := ball_subset_ball hr₀
  refine ⟨r, ⟨⟨lt_min h₀.pos (by positivity), hr₀.trans h₀.small,
    fun _ ha ↦ h₀.range (hsub ha), fun a ha ↦ h₀.lower a (hsub ha),
    fun a ha ↦ h₀.upper a (hsub ha)⟩, ?_⟩⟩
  linarith
  -- END PROOF

end LeanLibrary.ParameterIncrement

module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Defs

public section

namespace LeanLibrary.FixedCoordinateComparison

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
open LeanLibrary.PeriodDrift

theorem extract_point {D C ε b t : ℝ} (hc : 0 < C) (he : 0 < ε) (hb : 0 < b)
    (hd : Drift b (t * Complex.I))
    (hv : ∀ a : ℝ, 0 < a → a ≤ b → ∀ w : ℂ, w.im = t → Valid D a w) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ b-a < ε ∧ ∃ w : ℂ, w.im = t ∧
      Valid D a w ∧ Valid D b w ∧ C * (b-a) < ‖liftMap Qzero a w - liftMap Qzero b w‖ := by
  -- BEGIN PROOF
  obtain ⟨a, ha, hab, hagap, w, hw, hlarge⟩ := hd C ε hc he
  have ht : w.im = t := by simpa using hw
  exact ⟨a, ha, hab, hagap, w, ht, hv a ha hab.le w ht, hv b hb le_rfl w ht, hlarge⟩
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison

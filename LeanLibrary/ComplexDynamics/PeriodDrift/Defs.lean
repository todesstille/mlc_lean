module

public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Result

@[expose] public section
noncomputable section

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

def nearby (b : ℝ) (n : ℕ) := 2 * n * b / (2 * n + 1)
def remote (a : ℝ) (n : ℕ) (w : ℂ) := w + (n : ℂ)/(a : ℂ)

def Drift (b : ℝ) (w : ℂ) : Prop :=
  ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ a : ℝ, 0 < a ∧ a < b ∧ b-a < ε ∧
    ∃ v : ℂ, v.im = w.im ∧
      C * (b-a) < ‖liftMap Qzero a v - liftMap Qzero b v‖

end LeanLibrary.PeriodDrift

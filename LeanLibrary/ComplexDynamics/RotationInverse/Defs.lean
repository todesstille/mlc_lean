module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationInverse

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

def scaleR (r : ℝ) : ℝ := r / 100000
def targetR (r : ℝ) : ℝ := scaleR r / 2
def lossR (r : ℝ) : ℝ := 32000 / r
def chi (H : Family) (r : ℝ) := localInv (betaFamily H) (scaleR r)

structure MinusJet (b : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ b (ball 0 r)
  zero : b 0 = 0
  jet : HasDerivAt b (-1) 0
  bound : ∀ z ∈ ball (0 : ℂ) r, ‖b z‖ ≤ 240 * ‖z‖

structure Branch (b g : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ g (ball 0 (targetR r))
  right : RightInvOn g b (ball 0 (targetR r))
  small : ∀ z ∈ ball (0 : ℂ) (targetR r), ‖g z‖ ≤ 2 * ‖z‖
  value : ∀ z ∈ ball (0 : ℂ) (targetR r), ‖g z + z‖ ≤ lossR r * ‖z‖ ^ 2
  slope : ∀ z ∈ ball (0 : ℂ) (targetR r), ‖deriv g z + 1‖ ≤ lossR r * ‖z‖

end LeanLibrary.RotationInverse

module

public import LeanLibrary.ComplexDynamics.RotationInverse.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.DigitChart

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
open LeanLibrary.RotationInverse

def fraction (m v : ℂ) := (m-v)⁻¹
def digit (g : ℂ → ℂ) (m v : ℂ) := g (fraction m v)
def errDigit (r : ℝ) : ℝ := 8 * lossR r + 6

structure Large (r : ℝ) (m : ℂ) : Prop where
  big : 2 < ‖m‖
  fits : 2 / ‖m‖ < targetR r
  margin : 4 * errDigit r < ‖m‖

structure Chart (b g : ℂ → ℂ) (m : ℂ) (r : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ (digit g m) (ball 0 r)
  injective : InjOn (digit g m) (ball 0 r)
  maps : MapsTo (digit g m) (ball 0 r) (ball 0 (r/2))
  value : ∀ v ∈ ball (0 : ℂ) r, ‖digit g m v + m⁻¹‖ ≤ errDigit r / ‖m‖^2
  slope : ∀ v ∈ ball (0 : ℂ) r, ‖deriv (digit g m) v + (m⁻¹)^2‖ ≤ errDigit r / ‖m‖^3
  sector : ∀ v ∈ ball (0 : ℂ) r, ‖m * digit g m v + 1‖ < 1/4
  output : ∀ v ∈ ball (0 : ℂ) r, -(b (digit g m v))⁻¹ = v - m

end LeanLibrary.DigitChart

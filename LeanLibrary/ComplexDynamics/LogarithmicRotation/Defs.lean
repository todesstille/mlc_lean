module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Result
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

def kappa : ℂ := 2 * Real.pi * Complex.I
def turn (a : ℂ) := Complex.exp (kappa * a)
def fixedPt (h : ℂ → ℂ) (a : ℂ) := sigma h (turn a)
def beta (h : ℂ → ℂ) (a : ℂ) := Complex.log (second h (turn a)) / kappa
def betaFamily (H : Family) (a : ℂ) := beta (H a) a

structure SmallAngles (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/100
  range : MapsTo turn (ball 0 r) window
  lower : ∀ a ∈ ball (0 : ℂ) r, ‖a‖ ≤ ‖turn a - 1‖
  upper : ∀ a ∈ ball (0 : ℂ) r, ‖turn a - 1‖ ≤ 10 * ‖a‖

structure HolomorphicBase (H : Family) (r : ℝ) : Prop where
  base : ∀ a ∈ ball (0 : ℂ) r, H a ∈ baseClass
  joint : AnalyticOnNhd ℂ (uncurry H) (ball 0 r ×ˢ ball 0 (1/2))

end LeanLibrary.LogarithmicRotation

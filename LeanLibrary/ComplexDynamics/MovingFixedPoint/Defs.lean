module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Result
public import TauCeti.Analysis.Analytic.Inverse

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

abbrev Family := ℂ → ℂ → ℂ

def moving (H : Family) (L : ℂ → ℂ) (a : ℂ) := twist (H a) (L a)
def point (H : Family) (L : ℂ → ℂ) (a : ℂ) := sigma (H a) (L a)
def mult (H : Family) (L : ℂ → ℂ) (a : ℂ) := second (H a) (L a)

structure Varies (H : Family) (L : ℂ → ℂ) (U : Set ℂ) : Prop where
  domain : IsOpen U
  base : ∀ a ∈ U, H a ∈ baseClass
  parameter : AnalyticOnNhd ℂ L U
  range : MapsTo L U window
  joint : AnalyticOnNhd ℂ (uncurry H) (U ×ˢ ball 0 (1/2))

end LeanLibrary.MovingFixedPoint

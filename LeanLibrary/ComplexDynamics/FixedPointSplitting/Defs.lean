module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

def window : Set ℂ := ball 1 (radius/32)
def localDisk : Set ℂ := ball 0 (radius/4)
def source (h : ℂ → ℂ) (l : ℂ) := localInv (slopeMap h) radius l⁻¹
def sigma (h : ℂ → ℂ) (l : ℂ) := source h l / l
def second (h : ℂ → ℂ) (l : ℂ) := deriv (twist h l) (sigma h l)

structure SourceData (h : ℂ → ℂ) (l : ℂ) : Prop where
  range : source h l ∈ ball (0 : ℂ) radius
  value : slopeMap h (source h l) = l⁻¹
  analytic : AnalyticAt ℂ (source h) l
  lower : ‖l-1‖ ≤ 8 * ‖source h l‖
  upper : ‖source h l‖ ≤ 3 * ‖l-1‖

end LeanLibrary.FixedPointSplitting

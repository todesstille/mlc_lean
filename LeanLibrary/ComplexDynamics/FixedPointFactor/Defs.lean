module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Result
public import LeanLibrary.ComplexDynamics.CylinderProjection.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedPointFactor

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

def cofactor (h : ℂ → ℂ) (l z : ℂ) :=
  l^2 * dslope (slopeMap h) (source h l) (l*z)

structure FactorData (h : ℂ → ℂ) (l : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (cofactor h l) localDisk
  bound : ∀ z ∈ localDisk, ‖cofactor h l z‖ ≤ 16
  identity : ∀ z, twist h l z = z + z*(z-sigma h l)*cofactor h l z
  origin : 1 - sigma h l * cofactor h l 0 = l
  target : 1 + sigma h l * cofactor h l (sigma h l) = second h l

end LeanLibrary.FixedPointFactor

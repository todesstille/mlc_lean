module

public import LeanLibrary.ComplexDynamics.CylinderLift.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PoleAvoidance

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

/-- Interior of the complement of the union of open pole disks. -/
def theta (a : ℂ) (D : ℝ) :=
  interior ((⋃ n : ℤ, ball ((n : ℂ)/a) D)ᶜ)

def exclusion (δ : ℝ) := 120 / δ

end LeanLibrary.PoleAvoidance

module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorReflection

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
open scoped ComplexConjugate

def mirror (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))
def angleMirror (a : ℂ) := -conj a
def reflectSet (S : Set ℂ) := {z | conj z ∈ S}

end LeanLibrary.SectorReflection

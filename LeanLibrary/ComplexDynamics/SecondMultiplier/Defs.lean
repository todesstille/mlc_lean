module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

def errorConstant : ℝ := 8000000

end LeanLibrary.SecondMultiplier

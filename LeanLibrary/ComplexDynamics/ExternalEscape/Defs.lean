module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

def squareIter (n : ℕ) (z : ℂ) : ℂ := z ^ ((2 : ℕ) ^ n)

end LeanLibrary.ExternalEscape

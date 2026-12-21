module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

def seedDisk : Set ℂ := ball 0 (1/32)
def neighborBound (n : ℕ) : ℝ := 8 * (2/3)^n

end LeanLibrary.ExternalContraction

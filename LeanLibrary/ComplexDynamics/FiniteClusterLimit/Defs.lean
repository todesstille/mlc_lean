module

public import LeanLibrary.ComplexDynamics.ExternalLimits.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

def endPoints (f : ℝ → ℂ) : Set ℂ := {x | MapClusterPt x (𝓝[>] (0 : ℝ)) f}

end LeanLibrary.FiniteClusterLimit

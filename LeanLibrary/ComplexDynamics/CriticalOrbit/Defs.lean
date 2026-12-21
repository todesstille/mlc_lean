module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Result
public import LeanLibrary.ComplexDynamics.CriticalPetal.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

def rate (n : ℕ) : ℝ := 4 / (27 + 2*(n : ℝ))

def post (h : ℂ → ℂ) (n : ℕ) := h^[n] criticalValue

end LeanLibrary.CriticalOrbit

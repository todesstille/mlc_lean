module

public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure

def petalScale (a A : ℂ) (ν : ℕ) (z : ℂ) := (-(ν:ℂ)*A*(z-a)^ν)⁻¹
def petalFactor (a : ℂ) (ν : ℕ) (h : ℂ → ℂ) (z : ℂ) := 1 + (z-a)^ν * h z
def petalStep (ν : ℕ) (A v b : ℂ) :=
  b * (∑ i ∈ Finset.range ν, v^i) / ((ν:ℂ)*A*v^ν)

end LeanLibrary.ParabolicDrift

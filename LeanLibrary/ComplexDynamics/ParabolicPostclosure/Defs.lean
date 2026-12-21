module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicPostclosure

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk

def cyclePoints (c a : ℂ) (m : ℕ) :=
  (fun i => (quadraticMap c)^[i] a) '' Iio m

def phaseCompact (f : ℂ → ℂ) (a : ℂ) (m k : ℕ) :=
  (fun i => f^[i] 0) '' Iio k ∪
    cycleCompact f m (insert a (Set.range (fun n : ℕ => f^[m*n+k] 0)))

end LeanLibrary.ParabolicPostclosure

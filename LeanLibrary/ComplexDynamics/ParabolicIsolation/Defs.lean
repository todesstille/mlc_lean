module

public import LeanLibrary.ComplexDynamics.ParabolicDrift.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

def trappedAt (c a : ℂ) (m : ℕ) (r : ℝ) :=
  ∀ x ∈ juliaBoundary c, (∀ n : ℕ, ((quadraticMap c)^[m])^[n] x ∈ ball a r) → x = a

def highPetal (W : ℂ → ℂ) (T : ℝ) := {z | T < (W z).re}

end LeanLibrary.ParabolicIsolation

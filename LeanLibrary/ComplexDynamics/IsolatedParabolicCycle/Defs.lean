module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.IsolatedParabolicCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation

def isolatingUnion (P : Set ℂ) (r : ℝ) := ⋃ a ∈ P, ball a r

structure TrappingCover (c : ℂ) (m : ℕ) (P U : Set ℂ) : Prop where
  finite : P.Finite
  domain : IsOpen U
  covers : P ⊆ U
  trapped : ∀ x ∈ juliaBoundary c, (∀ n : ℕ, ((quadraticMap c)^[m])^[n] x ∈ U) → x ∈ P

end LeanLibrary.IsolatedParabolicCycle

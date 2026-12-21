module

public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

def thinImage (c x : ℂ) (n : ℕ) (R : ℝ) (S : Set ℂ) : Prop :=
  ∀ y ∈ S, dist ((quadraticMap c)^[n] y) ((quadraticMap c)^[n] x) < R/2

end LeanLibrary.InverseArc

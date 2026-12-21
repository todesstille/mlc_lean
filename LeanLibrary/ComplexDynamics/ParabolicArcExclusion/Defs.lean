module

public import LeanLibrary.ComplexDynamics.ThinArcLimit.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicArcExclusion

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
open LeanLibrary.InverseArc
open LeanLibrary.ThinArcLimit

def thinExcluded (c : ℂ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∀ x y S b d, ¬ ThinArcs c x y ε S b d

end LeanLibrary.ParabolicArcExclusion

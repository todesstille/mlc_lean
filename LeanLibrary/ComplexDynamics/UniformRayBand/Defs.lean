module

public import LeanLibrary.ComplexDynamics.QuadraticSecants.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformRayBand

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar

def goodBand (g : ℂ → ℂ) (U : Set ℂ) (D ε t : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ v ∈ Icc (1 : ℝ) D,
    dynRay g u t ∈ U ∧ dist (dynRay g u t) (dynRay g u (v*t)) < ε

end LeanLibrary.UniformRayBand

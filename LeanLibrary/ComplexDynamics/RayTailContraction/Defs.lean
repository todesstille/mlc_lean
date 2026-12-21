module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayTailContraction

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
open LeanLibrary.UniformRayBand

def smallTail (g : ℂ → ℂ) (T ε : ℝ) :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ t s : ℝ, 0 < t → t ≤ s → s < T →
    dist (dynRay g u t) (dynRay g u s) ≤ ε

def tailBound (g : ℂ → ℂ) (T D ε : ℝ) (n : ℕ) :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ t s : ℝ, 0 < t → t ≤ s → s < T → s ≤ D^n*t →
    dist (dynRay g u t) (dynRay g u s) ≤ ε

structure ExpandingBand (g : ℂ → ℂ) (f : ℂ → ℂ) (V : ℂ → ℂ) (T D ε : ℝ) : Prop where
  scale : 1 < D
  positive : 0 < ε
  iterate : ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → f (dynRay g u t) = dynRay g (V u) (D*t)
  unit : ∀ u : ℂ, ‖u‖ = 1 → ‖V u‖ = 1
  expands : ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < T → expandsAt f (2*ε) (dynRay g u t)
  band : ∀ u : ℂ, ‖u‖ = 1 → ∀ t s : ℝ, 0 < t → t ≤ s → s < T → s ≤ D*t →
    dist (dynRay g u t) (dynRay g u s) ≤ ε/2

end LeanLibrary.RayTailContraction

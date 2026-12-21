module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstArcImages

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation

def rayArc (g : ℂ → ℂ) (u : ℂ) (t s : ℝ) :=
  dynRay g u '' Icc t s

def smallImages (c : ℂ) (S : Set ℂ) (k : ℕ) (ε : ℝ) :=
  ∀ z ∈ S, ∀ w ∈ S, dist ((quadraticMap c)^[k] z) ((quadraticMap c)^[k] w) ≤ 2*ε

end LeanLibrary.FirstArcImages

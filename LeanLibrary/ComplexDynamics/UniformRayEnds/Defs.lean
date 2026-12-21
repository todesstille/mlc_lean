module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformRayEnds

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ExternalEscape

def UniformEnd (c u x : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ t : ℝ, 0 < t → t ≤ s →
      dynRay (seriesAt d) u t ∈ ball x ε

end LeanLibrary.UniformRayEnds

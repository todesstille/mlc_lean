module

public import LeanLibrary.ComplexDynamics.FirstArcImages.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicTails

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit

def endSequence (g : ℂ → ℂ) (u : ℕ → ℂ) (t : ℕ → ℝ) (i : ℕ) :=
  dynRay g (u i) (t i)

end LeanLibrary.ParabolicTails

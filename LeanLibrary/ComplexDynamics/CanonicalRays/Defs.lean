module

public import LeanLibrary.ComplexDynamics.ExteriorStability.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalRays

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability

open Classical in
def seriesAt (c : ℂ) : ℂ → ℂ :=
  if hc : c ∈ mandelbrotSet then Classical.choose (exterior_chart hc) else fun _ => 1

def externalAt (p : ℂ × ℂ) := externalPoint (seriesAt p.1) p.2
def rayAt (u : ℂ) (p : ℂ × ℝ) := dynRay (seriesAt p.1) u p.2

end LeanLibrary.CanonicalRays

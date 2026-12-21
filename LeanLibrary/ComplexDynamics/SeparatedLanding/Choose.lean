module

public import LeanLibrary.ComplexDynamics.SeparatedLanding.Defs

public section

namespace LeanLibrary.SeparatedLanding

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
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.ExternalEscape

theorem trace_lands {g : ℂ → ℂ} {u : ℂ} (hc : Cauchy (Filter.map (dynRay g u) (𝓝[>] (0 : ℝ)))) :
    Lands g u (traceRay g u) := by
  -- BEGIN PROOF
  have h : ∃ x, Lands g u x := cauchy_map_iff_exists_tendsto.mp hc
  rw [traceRay, dite_eq_left h]
  exact Classical.choose_spec h
  -- END PROOF

end LeanLibrary.SeparatedLanding

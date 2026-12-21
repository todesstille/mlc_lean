module

public import LeanLibrary.ComplexDynamics.RayAccumulation.Defs

public section

namespace LeanLibrary.RayAccumulation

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

theorem endpoint_boundary {c u x : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (hx : x ∈ endPoints (dynRay g u)) : x ∈ juliaBoundary c := by
  -- BEGIN PROOF
  obtain ⟨t, ht, ht₀, hf⟩ := sample_endpoint hx
  have hp (n : ℕ) := ray_potential h (ray_arg hu (ht n)).1 (ray_arg hu (ht n)).2
  exact boundary_of_sequence (fun n ↦ (hp n).1) hf
    (ht₀.congr' (Eventually.of_forall (fun n ↦ (hp n).2.symm)))
  -- END PROOF

end LeanLibrary.RayAccumulation

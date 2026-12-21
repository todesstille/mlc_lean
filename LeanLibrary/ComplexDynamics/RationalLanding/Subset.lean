module

public import LeanLibrary.ComplexDynamics.RationalLanding.Defs

public section

namespace LeanLibrary.RationalLanding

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

theorem endpoints_finite {g : ℂ → ℂ} {c u : ℂ} {m n : ℕ} (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (he : squareIter m u = squareIter n u)
    (hf : {x : ℂ | (quadraticMap c)^[m] x = (quadraticMap c)^[n] x}.Finite) :
    (endPoints (dynRay g u)).Finite := by
  -- BEGIN PROOF
  exact hf.subset fun _ hx => endpoint_equation h hu he hx
  -- END PROOF

end LeanLibrary.RationalLanding

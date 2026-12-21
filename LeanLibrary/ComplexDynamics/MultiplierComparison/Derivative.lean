module

public import LeanLibrary.ComplexDynamics.MultiplierComparison.Defs

public section

namespace LeanLibrary.MultiplierComparison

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
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk
open LeanLibrary.RayOmission
open LeanLibrary.RayReturn

theorem return_derivative (c x : ℂ) (p : ℕ) :
    HasDerivAt ((quadraticMap c)^[p]) (deriv ((quadraticMap c)^[p]) x) x := by
  -- BEGIN PROOF
  exact ((differentiable_quadraticMap c).iterate p x).hasDerivAt
  -- END PROOF

end LeanLibrary.MultiplierComparison

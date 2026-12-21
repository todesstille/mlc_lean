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

theorem landing_unique {g : ℂ → ℂ} {u x y : ℂ} (hx : Lands g u x) (hy : Lands g u y) : x = y := by
  -- BEGIN PROOF
  exact tendsto_nhds_unique hx hy
  -- END PROOF

end LeanLibrary.RationalLanding

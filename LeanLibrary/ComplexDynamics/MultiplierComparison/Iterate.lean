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

theorem iterated_derivative {f : ℂ → ℂ} {x a : ℂ} (hd : HasDerivAt f a x)
    (hx : f x = x) (m : ℕ) : f^[m] x = x ∧ HasDerivAt (f^[m]) (a^m) x := by
  -- BEGIN PROOF
  have hx' : IsFixedPt f x := hx
  exact ⟨hx'.iterate m, HasDerivAt.iterate x hd hx m⟩
  -- END PROOF

end LeanLibrary.MultiplierComparison

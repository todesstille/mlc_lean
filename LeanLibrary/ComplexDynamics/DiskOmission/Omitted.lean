module

public import LeanLibrary.ComplexDynamics.DiskOmission.Defs

public section

namespace LeanLibrary.DiskOmission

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

theorem omitted_normalized {f : ℂ → ℂ} {Y : ℂ} (hd : deriv f 0 ≠ 0) (hy : Y ∉ f '' unitBall) :
    (Y - f 0) / deriv f 0 ∉ centerNorm f '' unitBall := by
  -- BEGIN PROOF
  rintro ⟨z, hz, heq⟩
  apply hy
  refine ⟨z, hz, ?_⟩
  exact sub_left_inj.mp ((div_left_inj₀ hd).mp heq)
  -- END PROOF

end LeanLibrary.DiskOmission

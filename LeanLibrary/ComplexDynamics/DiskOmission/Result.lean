module

public import LeanLibrary.ComplexDynamics.DiskOmission.Regular
public import LeanLibrary.ComplexDynamics.DiskOmission.Normalize
public import LeanLibrary.ComplexDynamics.DiskOmission.Omitted
public import LeanLibrary.ComplexDynamics.DiskOmission.Factor
public import LeanLibrary.ComplexDynamics.DiskOmission.Growth
public import LeanLibrary.ComplexDynamics.DiskOmission.Cancel

public section
noncomputable section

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

variable {f : ℂ → ℂ} {w Y : ℂ}

theorem disk_omission (ha : AnalyticOnNhd ℂ f unitBall) (hi : InjOn f unitBall)
    (hw : w ∈ unitBall) (hy : Y ∉ f '' unitBall) :
    ‖f w - f 0‖ ≤ omitFactor w * ‖Y - f 0‖ := by
  have hd := disk_slope ha hi
  exact unnormalize hd (growth_and_omission (normalize_univalent ha hi hd) hw
    (omitted_normalized hd hy))

end LeanLibrary.DiskOmission

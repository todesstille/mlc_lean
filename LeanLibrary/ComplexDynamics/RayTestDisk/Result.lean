module

public import LeanLibrary.ComplexDynamics.RayTestDisk.Radius
public import LeanLibrary.ComplexDynamics.RayTestDisk.Probe
public import LeanLibrary.ComplexDynamics.RayTestDisk.Values
public import LeanLibrary.ComplexDynamics.RayTestDisk.Denominator
public import LeanLibrary.ComplexDynamics.RayTestDisk.Right
public import LeanLibrary.ComplexDynamics.RayTestDisk.Analytic
public import LeanLibrary.ComplexDynamics.RayTestDisk.Injective
public import LeanLibrary.ComplexDynamics.RayTestDisk.Late

public section
noncomputable section

namespace LeanLibrary.RayTestDisk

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

variable {D : ℝ} {w : ℂ}

theorem probe_ratio_pos (hd : 2 ≤ D) : 0 < radiusRatio D :=
  (ratio_bounds hd).1.trans (ratio_bounds hd).2.1

theorem probe_inside (hd : 2 ≤ D) : probePoint D ∈ unitBall :=
  probe_mem (ratio_bounds hd).1 (ratio_bounds hd).2.1

theorem probe_range (hd : 2 ≤ D) (hw : w ∈ unitBall) :
    0 < (probeMap D w).re ∧ ‖probeMap D w‖ < 2*D :=
  (reciprocal_range hd (probe_denominator (probe_ratio_pos hd) hw)).2

theorem probe_regular (hd : 2 ≤ D) :
    AnalyticOnNhd ℂ (probeMap D) unitBall ∧ Injective (probeMap D) :=
  ⟨probe_analytic (fun _ hw =>
    (reciprocal_range hd (probe_denominator (probe_ratio_pos hd) hw)).1),
   probe_injective (probe_ratio_pos hd)⟩

end LeanLibrary.RayTestDisk

module

public import LeanLibrary.ComplexDynamics.DiskOmission.Result

@[expose] public section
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

def radiusRatio (D : ℝ) := 1 - 1/(2*D)
def probePoint (D : ℝ) : ℂ := (((1-1/D) / radiusRatio D : ℝ) : ℂ)
def probeMap (D : ℝ) (w : ℂ) := (1 - (radiusRatio D : ℂ) * w)⁻¹
def probeCost (D : ℝ) := omitFactor (probePoint D)

end LeanLibrary.RayTestDisk

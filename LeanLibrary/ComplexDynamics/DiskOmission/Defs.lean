module

public import LeanLibrary.ComplexDynamics.RationalLanding.Result
public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion

@[expose] public section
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

def centerNorm (f : ℂ → ℂ) (z : ℂ) := (f z - f 0) / deriv f 0
def omitFactor (w : ℂ) : ℝ := 4 * (‖w‖ / (1 - ‖w‖)^2)

end LeanLibrary.DiskOmission

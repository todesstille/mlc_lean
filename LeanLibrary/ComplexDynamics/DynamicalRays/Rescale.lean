module

public import LeanLibrary.ComplexDynamics.DynamicalRays.Defs

public section

namespace LeanLibrary.DynamicalRays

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

theorem rescale_direction {u : ℂ} {t : ℝ} (hd : depth (radiusPoint u t) = t) (b : ℝ) :
    rescaledArg (radiusPoint u t) b = radiusPoint u (b*t) := by
  -- BEGIN PROOF
  rw [rescaledArg, hd]
  simp only [radiusPoint, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring
  -- END PROOF

end LeanLibrary.DynamicalRays

module

public import LeanLibrary.ComplexDynamics.RayOmission.Defs

public section

namespace LeanLibrary.RayOmission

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

theorem window_values (g : ℂ → ℂ) (u : ℂ) {D : ℝ} (hd : 2 ≤ D) (t : ℝ) :
    rayWindow g u D t 0 = dynRay g u t ∧
    rayWindow g u D t (probePoint D) = dynRay g u (D*t) := by
  -- BEGIN PROOF
  obtain ⟨h0, h1⟩ := probe_values hd (probe_ratio_pos hd)
  constructor
  · simp only [rayWindow, probeArg, dynRay, radiusPoint, h0, mul_one, Complex.ofReal_exp,
      Complex.ofReal_neg]
  · simp only [rayWindow, probeArg, dynRay, radiusPoint, h1, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_mul]
    rw [mul_comm (D : ℂ) (t : ℂ), neg_mul]
  -- END PROOF

end LeanLibrary.RayOmission

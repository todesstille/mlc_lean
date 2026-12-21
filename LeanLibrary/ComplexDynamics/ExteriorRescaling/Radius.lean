module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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

theorem arg_radius {z : ℂ} (hz : z ∈ puncturedBall) (w : ℂ) :
    ‖rescaledArg z w‖ = Real.exp (-(depth z * w.re)) := by
  -- BEGIN PROOF
  rw [rescaledArg, norm_mul, Complex.norm_exp, depth_radius hz, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re, Complex.one_re]
  ring
  -- END PROOF

end LeanLibrary.ExteriorRescaling

module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Defs

public section

namespace LeanLibrary.RayQuadrant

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
open LeanLibrary.BottcherUniqueness

theorem square_negative {c : ℂ} {s : ℝ} {f : ℂ → ℂ} {v : ℂ}
    (hc : 0 < c.im) (hs : 0 < s) (hf : (f (↑(s^2 : ℝ))).im ≤ 0)
    (he : v^2 = radicand c f s) : (v^2).im < 0 := by
  -- BEGIN PROOF
  rw [he, radicand, ← Complex.ofReal_pow, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  exact sub_neg.mpr (hf.trans_lt (mul_pos hc (pow_pos hs 2)))
  -- END PROOF

end LeanLibrary.RayQuadrant

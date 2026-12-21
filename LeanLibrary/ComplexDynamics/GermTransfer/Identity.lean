module

public import LeanLibrary.ComplexDynamics.GermTransfer.Defs

public section

namespace LeanLibrary.GermTransfer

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

theorem ratio_value {g H j A B D : ℂ → ℂ} {z : ℂ} (hz : z ∈ puncturedBall)
    (hj : j z ∈ puncturedBall) (hu : externalPoint g z ≠ 0)
    (hv : H (externalPoint g z) ≠ H 0) (he : externalPoint g (j z) = H (externalPoint g z))
    (ha : Complex.exp (A (externalPoint g z)) =
      (H (externalPoint g z) - H 0) / externalPoint g z)
    (hb : diskLog g (H 0) B) (hd : diskLog g 0 D) :
    Complex.exp (B (j z) - A (externalPoint g z) - D z) = j z / z := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
  exact log_ratio hu (sub_ne_zero.mpr hv) hn ha
    (by simpa only [he] using hb.2 (j z) hj)
    (by simpa only [sub_zero] using hd.2 z hz)
  -- END PROOF

end LeanLibrary.GermTransfer

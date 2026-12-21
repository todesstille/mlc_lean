module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Defs

public section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

theorem pull_equal {g : ℂ → ℂ} {c z w : ℂ} (hc : c ∈ mandelbrotSet) (h : ExternalSeries c g)
    (hz : z ∈ puncturedBall) (hw : w ∈ puncturedBall)
    (he : externalPoint g z = externalPoint g w) (hs : z^2 = w^2) : z = w := by
  -- BEGIN PROOF
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with heq | hneg
  · exact heq
  · rw [hneg, external_neg (series_even h) hw] at he
    exact (series_ne_zero hc h hw (CharZero.neg_eq_self_iff.mp he)).elim
  -- END PROOF

end LeanLibrary.ExternalUniformization

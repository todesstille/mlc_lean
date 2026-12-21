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

theorem descend_equal {g : ℂ → ℂ} {c z w : ℂ} (h : ExternalSeries c g)
    (hz : z ∈ puncturedBall) (hw : w ∈ puncturedBall) (he : externalPoint g z = externalPoint g w)
    (hp : ∀ u ∈ puncturedBall, ∀ v ∈ puncturedBall, externalPoint g u = externalPoint g v →
      u^2 = v^2 → u = v)
    {n : ℕ} (hn : squareIter n z = squareIter n w) : z = w := by
  -- BEGIN PROOF
  induction n with
  | zero => simpa only [squareIter, pow_zero, pow_one] using hn
  | succ n ih =>
    rw [square_succ n z, square_succ n w] at hn
    apply ih
    refine hp _ (square_iter_domain hz n) _ (square_iter_domain hw n) ?_ hn
    rw [← external_iterate h hz (square_iter_domain hz) (fun j => square_succ j z) n,
      ← external_iterate h hw (square_iter_domain hw) (fun j => square_succ j w) n, he]
  -- END PROOF

end LeanLibrary.ExternalUniformization

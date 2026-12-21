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

theorem equal_powers {g : ℂ → ℂ} {c z w : ℂ} (h : ExternalSeries c g)
    (hz : z ∈ puncturedBall) (hw : w ∈ puncturedBall) (he : externalPoint g z = externalPoint g w) :
    ∃ n : ℕ, squareIter n z = squareIter n w := by
  -- BEGIN PROOF
  obtain ⟨V, hV, hi⟩ := (chart_at_infinity h).1
  have hz' : ∀ᶠ n in atTop, squareIter n z ∈ V := square_iter_limit hz.1 hV
  have hw' : ∀ᶠ n in atTop, squareIter n w ∈ V := square_iter_limit hw.1 hV
  obtain ⟨n, hnz, hnw⟩ := (hz'.and hw').exists
  refine ⟨n, hi hnz hnw ?_⟩
  rw [← external_iterate h hz (square_iter_domain hz) (fun j => square_succ j z) n,
    ← external_iterate h hw (square_iter_domain hw) (fun j => square_succ j w) n, he]
  -- END PROOF

end LeanLibrary.ExternalUniformization

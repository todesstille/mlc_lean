module

public import LeanLibrary.ComplexDynamics.DirectMotion.Defs

public section

namespace LeanLibrary.DirectMotion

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

theorem direct_of_path {H : ℂ → ℂ} {A : ℂ → ℂ} {q L : unitInterval × puncturedPlane → ℂ}
    (hc : ContinuousOn A puncturedPlane) (ha : ∀ w : puncturedPlane, A w.val = L (1,w))
    (he : ∀ p, Complex.exp (L p) = q p)
    (hf : ∀ w : puncturedPlane, q (1,w) = (H w.val - H 0) / w.val) : Direct H := by
  -- BEGIN PROOF
  refine ⟨A, hc, ?_⟩
  intro w hw
  exact (congrArg Complex.exp (ha ⟨w, hw⟩)).trans
    ((he (1, ⟨w, hw⟩)).trans (hf ⟨w, hw⟩))
  -- END PROOF

end LeanLibrary.DirectMotion

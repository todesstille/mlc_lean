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

theorem final_slice {L : unitInterval × puncturedPlane → ℂ} (hc : Continuous L) :
    ∃ A : ℂ → ℂ, ContinuousOn A puncturedPlane ∧ ∀ w : puncturedPlane, A w.val = L (1,w) := by
  -- BEGIN PROOF
  classical
  let A (w : ℂ) := if hw : w ∈ puncturedPlane then L (1, ⟨w, hw⟩) else 0
  have he (w : puncturedPlane) : A w.val = L (1, w) := dif_pos w.property
  refine ⟨A, continuousOn_iff_continuous_domRestrict.mpr ?_, he⟩
  have hc' : Continuous (fun w : puncturedPlane => L (1, w)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have heq : puncturedPlane.domRestrict A = fun w : puncturedPlane => L (1, w) :=
    funext he
  rw [heq]
  exact hc'
  -- END PROOF

end LeanLibrary.DirectMotion

module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem projection_local {p : ℕ} (ho : IsOpen (locus p))
    (hl : IsLocalHomeomorphOn (mu p) (locus p)) :
    IsLocalHomeomorph (projection p) := by
  -- BEGIN PROOF
  have hval : IsLocalHomeomorph (Subtype.val : locus p → ℂ) :=
    ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorph ((Subtype.val : disk → ℂ) ∘ projection p) := by
    change IsLocalHomeomorph (mu p ∘ (Subtype.val : locus p → ℂ))
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hl.comp hval.isLocalHomeomorphOn (fun x _ ↦ x.property))
  have hdisk : IsOpen disk := isOpen_ball
  exact hcomp.of_comp hdisk.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (hcomp.continuous.subtype_mk (fun x ↦ (projection p x).property))
  -- END PROOF

end LeanLibrary.HyperbolicComponents

module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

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

theorem compact_gap {c : ℂ} {U : Set ℂ} (ho : IsOpen U) (hu : filled c ⊆ U) (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ w : ℂ, ‖w‖ ≤ R → potential c w < T → w ∈ U := by
  -- BEGIN PROOF
  let S := closedBall (0 : ℂ) R ∩ Uᶜ
  have hc : IsCompact S := (isCompact_closedBall (0 : ℂ) R).inter_right ho.isClosed_compl
  have hp (w : ℂ) (hw : w ∈ S) : 0 < potential c w := by
    have hg : 0 ≤ potential c w :=
      Polynomial.dynamicalGreen_nonneg (by simp : 2 ≤ (quadraticPoly c).natDegree) w
    exact lt_of_le_of_ne hg (fun he => hw.2 (hu (potential_zero.mp he.symm)))
  obtain ⟨T, hT, hb⟩ := hc.exists_forall_le' (continuous_potential c).continuousOn hp
  refine ⟨T, hT, ?_⟩
  intro w hw ht
  by_contra hn
  exact ht.not_ge (hb w ⟨mem_closedBall_zero_iff.mpr hw, hn⟩)
  -- END PROOF

end LeanLibrary.ExteriorCollar

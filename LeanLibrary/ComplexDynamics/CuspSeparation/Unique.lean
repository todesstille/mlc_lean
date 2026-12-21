module

public import LeanLibrary.ComplexDynamics.CuspSeparation.Compare

/-! CuspSeparation — Unique. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspSeparation

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.CuspInterior
variable {z w u v : ℂ} {r B : ℝ} {S : Set ℂ} {n : ℕ}

theorem unique {X Y : ℕ → ℂ}
    (hx : ∀ i, 0 ≤ (X i).re ∧ ‖X i‖ ≤ B) (hy : ∀ i, 0 ≤ (Y i).re ∧ ‖Y i‖ ≤ B)
    (he : ∀ i, 2 * ‖X i - Y i‖ = ‖changeLog (X (i+1))-changeLog (Y (i+1))‖) :
    X 0 = Y 0 := by
  let d (i : ℕ) := ‖X i - Y i‖
  have hm : Monotone d := by
    refine monotone_nat_of_le_succ fun i => ?_
    unfold d
    rcases eq_or_ne (X (i+1)) (Y (i+1)) with hh|hh
    · have h := he i
      rw [hh,sub_self,norm_zero] at h
      rw [hh,sub_self,norm_zero]
      linarith
    linarith [he i,reduces (hx (i+1)).1 (hy (i+1)).1 hh]
  have hb : BddAbove (range d) := by
    refine ⟨B+B,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hx i).2 (hy i).2)
  have hc := isCompact_closedBall (0:ℂ) B
  obtain ⟨⟨a,b⟩,_,φ,hφ,hp⟩ := (hc.prod hc).tendsto_subseq
    (x := fun i => (X (i+1),Y (i+1))) (fun i =>
      ⟨mem_closedBall_zero_iff.mpr (hx _).2,mem_closedBall_zero_iff.mpr (hy _).2⟩)
  have ha : Tendsto (fun n => X (φ n+1)) atTop (𝓝 a) := hp.fst_nhds
  have hb' : Tendsto (fun n => Y (φ n+1)) atTop (𝓝 b) := hp.snd_nhds
  have h₁ := ge_of_tendsto ((continuous_re.tendsto a).comp ha)
    (Eventually.of_forall fun i => (hx (φ i+1)).1)
  have h₂ := ge_of_tendsto ((continuous_re.tendsto b).comp hb')
    (Eventually.of_forall fun i => (hy (φ i+1)).1)
  have hh := tendsto_atTop_ciSup hm hb
  have ht : (⨆ i, d i) = ‖a-b‖ := tendsto_nhds_unique
    (hh.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)) (ha.sub hb').norm
  have he' : (2:ℝ)*(⨆ i, d i) = ‖changeLog a-changeLog b‖ := by
    apply tendsto_nhds_unique ((hh.comp hφ.tendsto_atTop).const_mul 2)
    exact ((((change_cont h₁).tendsto.comp ha).sub
      ((change_cont h₂).tendsto.comp hb')).norm).congr' (Eventually.of_forall fun i => (he _).symm)
  rw [ht] at he'
  have hab : a = b := Classical.byContradiction fun h => (reduces h₁ h₂ h).ne he'.symm
  rw [hab,sub_self,norm_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((le_ciSup hb 0).trans_eq ht) (norm_nonneg _)))

end LeanLibrary.CuspSeparation

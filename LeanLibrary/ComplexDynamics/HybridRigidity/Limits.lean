module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Uniformizer

/-! Control of the two ends of an arbitrary exterior chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

open Bornology
variable {K : Set ℂ} {z : ℂ}

theorem disk_ne (hz : z ∈ puncturedBall) : z ≠ 0 := hz.2
theorem disk_lt (hz : z ∈ puncturedBall) : ‖z‖ < 1 := by
  simpa only [unitBall,mem_ball,dist_zero_right] using hz.1

theorem disk_event : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ puncturedBall := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ)
    (show (0:ℝ) < 1 by norm_num))] with z h h' using ⟨h',h⟩

namespace Exterior
variable (E : Exterior K)

theorem inj : InjOn E.point puncturedBall :=
  fun _ hz _ hw he => (E.out hz).2.symm.trans ((congrArg E.coord he).trans (E.out hw).2)

theorem coordInj : InjOn E.coord Kᶜ :=
  fun _ hz _ hw he => (E.back hz).2.symm.trans ((congrArg E.point he).trans (E.back hw).2)

theorem numerator_bound : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ puncturedBall, ‖E.num z‖ ≤ C := by
  obtain ⟨R,hr,hi⟩ := E.compact.isBounded.subset_ball_lt 0 0
  obtain ⟨r,_,ht,hm⟩ := E.band isOpen_ball hi
  have hs : closedBall (0:ℂ) r ⊆ unitBall := closedBall_subset_ball ht
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0:ℂ) r).bddAbove_image
    (E.pole.continuousOn.norm.mono hs)
  refine ⟨max R B,lt_max_of_lt_left hr,fun z hz => ?_⟩
  rcases le_or_gt ‖z‖ r with hl|hl
  · exact le_max_of_le_right (hb (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hl)))
  · have hg := mem_ball_zero_iff.mp (hm (show z ∈ outerBand r from ⟨hl,disk_lt hz⟩))
    rw [E.identity hz,norm_mul]
    exact le_max_of_le_left ((mul_le_of_le_one_left (norm_nonneg _) (disk_lt hz).le).trans hg.le)

include E in
theorem far : ∀ᶠ x in cobounded ℂ, x ∈ Kᶜ := by
  rw [Metric.cobounded_eq_cocompact]
  exact E.compact.compl_mem_cocompact

theorem coord_zero : Tendsto E.coord (cobounded ℂ) (𝓝[≠] 0) := by
  obtain ⟨B,hb,h⟩ := E.numerator_bound
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,
    E.far.mono (fun x hx => (E.back hx).1.2)⟩
  intro ε he
  filter_upwards [E.far,tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (B/ε))]
    with x hx h'
  have hg := h _ (E.back hx).1
  rw [E.identity (E.back hx).1,(E.back hx).2,norm_mul] at hg
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_right (hg.trans_lt ((div_lt_iff₀' he).mp h')) (norm_nonneg x)

theorem point_inf : Tendsto E.point (𝓝[≠] 0) (cobounded ℂ) := by
  have h : Tendsto (fun z : ℂ => z / E.num z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hc := (E.pole 0 (mem_ball_self one_pos)).continuousAt
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div,Pi.div_def] using ((show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).div hc.tendsto
        E.residue).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    · filter_upwards [disk_event,mem_nhdsWithin_of_mem_nhds
        (hc.eventually (eventually_ne_nhds E.residue))] with z hz hn
      exact div_ne_zero (disk_ne hz) hn
  refine (tendsto_inv₀_nhdsNE_zero.comp h).congr' ?_
  filter_upwards [disk_event] with z hz
  simp only [comp_apply,inv_div,E.identity hz,mul_div_cancel_left₀ _ (disk_ne hz)]

theorem asymptotic : Tendsto (fun x => E.coord x * x) (cobounded ℂ) (𝓝 (E.num 0)) := by
  refine (((E.pole 0 (mem_ball_self one_pos)).continuousAt.tendsto).comp
    (tendsto_nhds_of_tendsto_nhdsWithin E.coord_zero)).congr' ?_
  filter_upwards [E.far] with x hx
  rw [comp_apply,E.identity (E.back hx).1,(E.back hx).2]

theorem edge {r : ℝ} (hr : r < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, x ∈ Kᶜ → r < ‖E.coord x‖ := by
  let W : Set (ℂ × ℂ) := {p | E.num p.2 ≠ p.2*p.1}
  have hs : K ×ˢ closedBall (0:ℂ) r ⊆ interior W := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have hu : z ∈ unitBall := closedBall_subset_ball hr hz
    have hn : E.num z ≠ z*x := by
      by_cases h : z = 0
      · simpa [h] using E.residue
      have hp : z ∈ puncturedBall := ⟨hu,h⟩
      rw [E.identity hp]
      exact fun he => (E.out hp).1 ((mul_left_cancel₀ h he).symm ▸ hx)
    apply mem_interior_iff_mem_nhds.mpr
    have hcont : ContinuousAt (fun p : ℂ × ℂ => E.num p.2 - p.2*p.1) (x,z) :=
      ((E.pole z hu).continuousAt.comp continuousAt_snd).sub
        (continuousAt_snd.mul continuousAt_fst)
    exact (hcont.eventually (eventually_ne_nhds (sub_ne_zero.mpr hn))).mono
      (fun p hp => sub_ne_zero.mp hp)
  obtain ⟨U,V,ho,_,hi,hv,hh⟩ := generalized_tube_lemma E.compact
    (isCompact_closedBall _ _) isOpen_interior hs
  refine ⟨U,ho,hi,fun x hx hn => lt_of_not_ge fun hl => ?_⟩
  have hw : (x,E.coord x) ∈ W := interior_subset (hh ⟨hx,hv (mem_closedBall_zero_iff.mpr hl)⟩)
  apply hw
  change E.num (E.coord x) = E.coord x * x
  rw [E.identity (E.back hn).1,(E.back hn).2]

end Exterior

end LeanLibrary.HybridRigidity

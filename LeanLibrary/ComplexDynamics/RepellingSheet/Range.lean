module

public import LeanLibrary.ComplexDynamics.RepellingSheet.Chamber

/-! Exact range and holomorphic inversion of the polynomial on the selected chamber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingSheet

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

theorem connected : IsPreconnected base := by
  let d := Real.sqrt (4/27)
  have hd : 0 < d := Real.sqrt_pos.mpr (by norm_num)
  have hq : d^2 = 4/27 := Real.sq_sqrt (by norm_num)
  have hl : d < 1 := by nlinarith
  let A := {u : ℂ | 0 < u.re}
  let B := {u : ℂ | d < u.im}
  let C := {u : ℂ | u.im < -d}
  let D := {u : ℂ | u.re < 0} ∩ {u : ℂ | 0 < u.im}
  let E := {u : ℂ | u.re < 0} ∩ {u : ℂ | u.im < 0}
  have he : base = A ∪ B ∪ C ∪ D ∪ E := by
    ext1 u
    simp only [base,A,B,C,D,E,mem_union,mem_inter_iff,mem_ofPred_eq]
    constructor
    · rintro (hr|⟨hi,h⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hr)))
      by_cases hr : 0 < u.re
      · exact Or.inl (Or.inl (Or.inl (Or.inl hr)))
      rcases h with hu|hu
      · have hx : u.re < 0 := lt_of_le_of_ne (le_of_not_gt hr) hu
        rcases hi.lt_or_gt with h1|h1
        · exact Or.inr ⟨hx,h1⟩
        · exact Or.inl (Or.inr ⟨hx,h1⟩)
      by_cases h1 : d < u.im
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      exact Or.inl (Or.inl (Or.inr (by nlinarith)))
    · rintro ((((h|h)|h)|⟨hx,hy⟩)|⟨hx,hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by linarith,Or.inr (by nlinarith)⟩
      · exact Or.inr ⟨by linarith,Or.inr (by nlinarith)⟩
      · exact Or.inr ⟨hy.ne',Or.inl hx.ne⟩
      · exact Or.inr ⟨hy.ne,Or.inl hx.ne⟩
  rw [he]
  have ha : IsPreconnected A := (convex_halfSpace_re_gt 0).isPreconnected
  have hb : IsPreconnected B := (convex_halfSpace_im_gt d).isPreconnected
  have hc : IsPreconnected C := (convex_halfSpace_im_lt (-d)).isPreconnected
  have hf : IsPreconnected D := ((convex_halfSpace_re_lt 0).inter
    (convex_halfSpace_im_gt 0)).isPreconnected
  have hg : IsPreconnected E := ((convex_halfSpace_re_lt 0).inter
    (convex_halfSpace_im_lt 0)).isPreconnected
  have hab := ha.union (1+I) (by simp [A]) (by simpa [B] using hl) hb
  have habc := hab.union (1-I) (Or.inl (by simp [A])) (by simpa [C] using hl) hc
  have habcd := habc.union (-1+I) (Or.inl (Or.inr (by simpa [B] using hl))) (by simp [D]) hf
  exact habcd.union (-1-I) (Or.inl (Or.inr (by simpa [C] using hl))) (by simp [E]) hg

theorem analytic_cover (v : ℂ) : AnalyticAt ℂ cover v :=
  (analyticAt_id.pow 3).add analyticAt_id

theorem regular (hv : v ∈ chamber) : deriv cover v ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (analytic_cover v)).mp
    ⟨_,chamber_open.mem_nhds hv,cover_injective⟩

theorem open_range : IsOpen (cover '' chamber) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨v,hv,rfl⟩
  exact regular_image (chamber_open.mem_nhds hv) (analytic_cover _) (regular hv)

theorem bounded_preimage (v : ℂ) : ‖v‖ ≤ ‖cover v‖ + 2 := by
  rcases le_or_gt ‖v‖ 2 with h|h
  · linarith [norm_nonneg (cover v)]
  have he := norm_sub_le (cover v) v
  rw [cover,add_sub_cancel_right,norm_pow] at he
  unfold cover
  nlinarith [mul_le_mul_of_nonneg_right
    (by nlinarith : 4 ≤ ‖v‖^2) (norm_nonneg v)]

theorem full_range : base ⊆ cover '' chamber := by
  have hz : (1:ℂ) ∈ chamber := by norm_num [chamber]
  apply connected.subset_of_closure_inter_subset open_range ⟨_,cover_maps hz,1,hz,rfl⟩
  rintro u ⟨hc,hs⟩
  let K := closedBall (0:ℂ) (‖u‖+3) ∩ closure chamber
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closure
  have hu : u ∈ closure (cover '' K) := by
    rw [mem_closure_iff_frequently] at hc ⊢
    apply (hc.and_eventually (show ∀ᶠ z in 𝓝 u, z ∈ ball u 1 from ball_mem_nhds u one_pos)).mono
    rintro _ ⟨⟨v,hv,rfl⟩,h⟩
    refine ⟨v,⟨mem_closedBall_zero_iff.mpr ?_,subset_closure hv⟩,rfl⟩
    rw [mem_ball,dist_eq_norm] at h
    linarith [bounded_preimage v,norm_le_norm_sub_add (cover v) u]
  rw [(hK.image (show Continuous cover by unfold cover;fun_prop)).isClosed.closure_eq] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  exact ⟨v,boundary hv.2 hs,rfl⟩

def solve (u : ℂ) := invFunOn cover chamber u

theorem solves (hu : u ∈ base) : solve u ∈ chamber ∧ cover (solve u) = u :=
  invFunOn_pos (full_range hu)

theorem solves_left (hv : v ∈ chamber) : solve (cover v) = v :=
  cover_injective.leftInvOn_invFunOn hv

theorem inverse_analytic : AnalyticOnNhd ℂ solve base := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := full_range hu
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 v] solve ∘ cover :=
    (show ∀ᶠ w in 𝓝 v, w ∈ chamber from chamber_open.mem_nhds hv).mono
      fun _ hw => (solves_left hw).symm
  exact (analyticAt_comp_iff_of_deriv_ne_zero (analytic_cover _) (regular hv)).mp
    (analyticAt_id.congr he)

end LeanLibrary.RepellingSheet

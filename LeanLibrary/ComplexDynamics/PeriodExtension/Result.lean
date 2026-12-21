module

public import LeanLibrary.ComplexDynamics.PeriodExtension.Lift

/-! PeriodExtension — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodExtension

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

open LeanLibrary.OrientedGerms
variable {M L W d : ℂ} {F G : ℂ → ℂ}

/-- Both projections are required only sufficiently far left. The
translation relations hold on the whole plane. -/
structure Lift (H J : ℂ → ℂ) (F : ℂ ≃ₜ ℂ) (M L : ℂ) : Prop where
  forward : Deck F M L
  inverse : Deck F.symm L M
  first : ∃ r : ℝ, ∀ z : ℂ, z.re < r → Complex.exp (F z) = H (Complex.exp z)
  second : ∃ r : ℝ, ∀ z : ℂ, z.re < r → Complex.exp (F.symm z) = J (Complex.exp z)

theorem log_positive (he : Complex.exp M = b) (hb : 1 < ‖b‖) : 0 < M.re := by
  rwa [← he,Complex.norm_exp,Real.one_lt_exp_iff] at hb

/-- A single displacement works simultaneously for every lift of
the source multiplier. The inverse branch is tied to the forward
one before the two continuations. -/
theorem logarithmic (h : Similar H J b a) :
    ∃ (d : ℂ) (F : ℂ ≃ₜ ℂ), Complex.exp d = a/b ∧
      ∀ M : ℂ, Complex.exp M = b →
        Complex.exp (M+d) = a ∧ Lift H J F M (M+d) := by
  obtain ⟨l,d,hd,hl⟩ := h.displacement
  have hc : Displacement H l b d := ⟨hl⟩
  have hj := hc.inverse h
  have hb := norm_pos_iff.mp (zero_lt_one.trans h.source)
  have he (M : ℂ) (hm : Complex.exp M = b) : Complex.exp (M+d) = a := by
    rw [Complex.exp_add,hm,hd,mul_div_cancel₀ _ hb]
  let M := Complex.log b
  have hm : Complex.exp M = b := Complex.exp_log hb
  have hm' := log_positive hm h.source
  have ha := he M hm
  have ha' := log_positive ha h.target
  obtain ⟨F,hF,r,hr⟩ := hc.lift hm' hm
  obtain ⟨G,hG,s,hs⟩ := hj.lift ha' ha
  rw [add_neg_cancel_right] at hG
  obtain ⟨u,hu⟩ := hc.project hr
  obtain ⟨v,hv⟩ := hj.project hs
  obtain ⟨t,ht⟩ := height h.oriented hu s
  obtain ⟨w,hw⟩ := height h.back hv r
  have hf : LeftInverse G F := by
    obtain ⟨q,hq⟩ := far_left (h.left.filter_mono nhdsWithin_le_nhds)
    apply hF.undo hG hm' (r:=min (min r u) (min t q))
    intro z hz
    simp only [lt_min_iff] at hz
    rw [hs _ (ht _ hz.2.1),inverse_offset,hu _ hz.1.2,hq _ hz.2.2,hr _ hz.1.1]
    ring
  have hg : LeftInverse F G := by
    apply hG.undo hF ha' (r:=min s (min v w))
    intro z hz
    simp only [lt_min_iff] at hz
    rw [hr _ (hw _ hz.2.2),hv _ hz.2.1,hs _ hz.1,inverse_offset]
    ring
  let A : ℂ ≃ₜ ℂ := ⟨⟨F,G,hf,hg⟩,hF.cont,hG.cont⟩
  refine ⟨d,A,hd,fun L hL => ⟨he L hL,?_,?_,⟨u,hu⟩,⟨v,hv⟩⟩⟩
  · refine ⟨hF.cont,fun z => ?_,hF.along⟩
    change F (z+L) = F z+(L+d)
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hL.trans hm.symm)
    rw [hk,← add_assoc]
    have hv' : Periodic (fun w => F w - w) vertical := fun w => by simp only [hF.along];abel
    have hh := hv'.zsmul k (z+M)
    rw [zsmul_eq_mul] at hh
    unfold vertical at hh
    rw [hF.across] at hh
    linear_combination hh
  · refine ⟨hG.cont,fun z => ?_,hG.along⟩
    change G (z+(L+d)) = G z+L
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((he L hL).trans ha.symm)
    have hv' : Periodic (fun w => G w - w) vertical := fun w => by simp only [hG.along];abel
    have hh := hv'.zsmul k (z+(M+d))
    rw [zsmul_eq_mul] at hh
    unfold vertical at hh
    rw [hG.across] at hh
    rw [hk,← add_assoc]
    linear_combination hh - hk

end LeanLibrary.PeriodExtension

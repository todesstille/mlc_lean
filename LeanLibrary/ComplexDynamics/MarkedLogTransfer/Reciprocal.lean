module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Promotion

/-! MarkedLogTransfer — Reciprocal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

variable {X Y : Set ℂ} {f g : ℂ → ℂ} {r S : ℝ}

/-- General comparison along a relation, with no surjectivity requirement
on the matching of parameters. -/
def Matches (X Y : Set ℂ) (f g : ℂ → ℂ) (C w : ℝ) :=
  ∀ t ∈ X, ∃ y ∈ Y, ∀ M, exp M = g y → Linked (f t) M C w

theorem Pair.inverse_modulus (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w)
    (hD : D ≤ C*w^2) (hm : M.re ≤ C*‖M‖^2) (hl : L.re ≤ C*‖L‖^2) :
    ‖M‖⁻¹ ≤ ‖L‖⁻¹ + price C*w := by
  have hh := norm_le_norm_sub_add M⁻¹ L⁻¹
  rw [norm_sub_rev,norm_inv,norm_inv] at hh
  linarith [h.reciprocal hc hw hD hm hl]

/-- Part I, Corollary 8.1. The input and output maxima may be attained
at unrelated points. This includes the regime of large marks. -/
theorem Reading.stay (h : Reading X f C r S) (h' : Reading Y g C r R)
    (hc : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (hw : 1 ≤ w)
    (hs : 0 < S) (hR : 0 < R) (hne : ∀ t ∈ Y, g t ≠ 0)
    (comp : Matches X Y f g C w) :
    R⁻¹ - (margin C r)⁻¹*w ≤ S⁻¹ := by
  obtain ⟨hp,hm,hhalf,_⟩ := margin_control hc hr hr'
  by_cases hh : w*R ≤ margin C r
  · have hm' : R ≤ r/2 := by
      have hb := mul_le_mul_of_nonneg_right (price_ge hc) hp.le
      have he : price C*margin C r = r/2 := by
        have hpp := price_ge hc
        unfold margin
        field_simp
      linarith [le_mul_of_one_le_left hR.le hw]
    have aux (t : ℂ) (ht : t ∈ X) :
        ∃ y ∈ Y, Linked (f t) (log (g y)) C w ∧
          (log (g y)).re ≤ C*R^2 ∧ ‖log (g y)‖ ≤ r/2 := by
      obtain ⟨y,hy,he⟩ := comp t ht
      have hy' := h'.le hy
      refine ⟨y,hy,he _ (exp_log (hne y hy)),?_,hy'.trans hm'⟩
      exact (h'.bend (by linarith) y hy).trans (by gcongr)
    have inputs (t : ℂ) (ht : t ∈ X) :
        ∃ M, Linked (f t) M C w ∧ M.re ≤ C*R^2 ∧ ‖M‖ ≤ r/2 := by
      obtain ⟨y,_,he⟩ := aux t ht
      exact ⟨_,he⟩
    obtain ⟨hs',H⟩ := h.promote hc hr hr' hw hR.le hh inputs
    obtain ⟨t,ht,he⟩ := h.attained
    obtain ⟨y,hy,hl,hb,hm''⟩ := aux t ht
    obtain ⟨D,hpair,hd,_⟩ := H t ht _ hl hb hm''
    have hpw := hpair.inverse_modulus hc hw hd (h'.bend (by linarith) y hy) (h.bend hs' t ht)
    rw [he] at hpw
    have hu := one_div_le_one_div_of_le (norm_pos_iff.mpr (re_pos_ne hpair.right)) (h'.le hy)
    rw [one_div,one_div] at hu
    have hk : price C ≤ (margin C r)⁻¹ := by
      rw [← one_div, le_div_iff₀ hp]
      linarith
    linarith [mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ w)]
  · have hh' : R⁻¹ ≤ (margin C r)⁻¹*w := by
      rw [← one_div, inv_mul_eq_div, div_le_div_iff₀ hR hp, one_mul]
      exact (not_le.mp hh).le
    linarith [inv_pos.mpr hs]

end LeanLibrary.MarkedLogTransfer

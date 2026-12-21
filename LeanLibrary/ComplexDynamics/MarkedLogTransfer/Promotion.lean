module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Price

/-! MarkedLogTransfer — Promotion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

variable {X : Set ℂ} {f : ℂ → ℂ} {r S : ℝ}

/-- The radius is taken on the whole copy. Bending is available only
after the global smallness test on that copy. -/
structure Reading (X : Set ℂ) (f : ℂ → ℂ) (C r S : ℝ) : Prop where
  maximum : IsGreatest ((fun x => ‖log (f x)‖) '' X) S
  bend : S ≤ r → ∀ x ∈ X, (log (f x)).re ≤ C*‖log (f x)‖^2

theorem Reading.attained (h : Reading X f C r S) : ∃ x ∈ X, ‖log (f x)‖ = S :=
  h.maximum.1

theorem Reading.nonneg (h : Reading X f C r S) : 0 ≤ S := by
  obtain ⟨x,_,he⟩ := h.attained
  exact he ▸ norm_nonneg _

theorem Reading.le (h : Reading X f C r S) (hx : z ∈ X) :
    ‖log (f z)‖ ≤ S := h.maximum.2 ⟨z,hx,rfl⟩

/-- The comparison may use a different lift and a different cost at each point. -/
def Linked (z M : ℂ) (C w : ℝ) :=
  ∃ L D, exp L = z ∧ Pair L M D ∧ D ≤ C*w^2

def margin (C r : ℝ) := r/(2*price C)

theorem margin_control (hc : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) :
    0 < margin C r ∧ margin C r ≤ r ∧ price C * margin C r ≤ 1/2 ∧
    price C * margin C r ^ 2 ≤ r/2 := by
  have hp := price_ge hc
  have hp' : 0 < price C := by linarith
  have hm : 0 < margin C r := div_pos hr (by positivity)
  have he : price C * margin C r = r/2 := by unfold margin; field_simp
  have hl : margin C r ≤ r := by nlinarith
  exact ⟨hm,hl,by linarith,by rw [sq,← mul_assoc,he]; nlinarith⟩

/-- Uniform promotion of a family of selected comparisons. In particular
there is no continuity requirement on the selections. -/
theorem Reading.promote {x : ℝ} (h : Reading X f C r S)
    (hc : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (hw : 1 ≤ w)
    (hx : 0 ≤ x) (hsmall : w*x ≤ margin C r)
    (inputs : ∀ t ∈ X, ∃ M, Linked (f t) M C w ∧ M.re ≤ C*x^2 ∧ ‖M‖ ≤ r/2) :
    S ≤ r ∧ ∀ t ∈ X, ∀ M, Linked (f t) M C w → M.re ≤ C*x^2 → ‖M‖ ≤ r/2 →
      ∃ D, Pair (log (f t)) M D ∧ D ≤ C*w^2 ∧
        ‖log (f t)‖ ≤ 2*‖M‖ ∧ ‖log (f t)-M‖ ≤ price C*(w*x)*‖log (f t)‖ := by
  obtain ⟨_,_,hhalf,hquarter⟩ := margin_control hc hr hr'
  have pp := price_ge hc
  have aux (t : ℂ) (M : ℂ) (hlink : Linked (f t) M C w) (hm : M.re ≤ C*x^2)
      (hm' : ‖M‖ ≤ r/2) : ‖log (f t)‖ ≤ r ∧ ∃ D, Pair (log (f t)) M D ∧ D ≤ C*w^2 := by
    obtain ⟨L,D,he,hp,hd⟩ := hlink
    have hu := (hp.coarse hc hw hd hm).1.trans
      ((show price C*(w*x)^2 ≤ price C * margin C r ^ 2 by gcongr).trans hquarter)
    have hl := (norm_le_norm_sub_add L M).trans (by linarith : ‖L-M‖+‖M‖ ≤ r)
    rw [← he,small_log (hl.trans hr')]
    exact ⟨hl,D,hp,hd⟩
  have hs : S ≤ r := by
    obtain ⟨t,ht,he⟩ := h.attained
    obtain ⟨M,hl,hm,hm'⟩ := inputs t ht
    exact he ▸ (aux t M hl hm hm').1
  refine ⟨hs,?_⟩
  intro t ht M hl hm hm'
  obtain ⟨D,hp,hd⟩ := (aux t M hl hm hm').2
  have hh := hp.fine hc hw hd hx (norm_nonneg _) hm (h.bend hs t ht)
  refine ⟨D,hp,hd,?_,hh⟩
  have hk : price C*(w*x) ≤ 1/2 := le_trans (by gcongr) hhalf
  linarith [norm_le_norm_sub_add (log (f t)) M,
    mul_le_mul_of_nonneg_right hk (norm_nonneg (log (f t)))]

end LeanLibrary.MarkedLogTransfer

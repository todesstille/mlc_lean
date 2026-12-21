module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Center

/-! MarkedLogTransfer — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

variable {X : Set ℂ} {f : ℂ → ℂ} {r S : ℝ}

/-- Parent bounds applied at the matched point, with a simultaneous
comparison at the parent. R itself may come from a neutral final level. -/
def Parent (X : Set ℂ) (f : ℂ → ℂ) (a : ℂ) (C w R Z : ℝ) :=
  ∀ t ∈ X, ∃ M, Linked (f t) M C w ∧ M.re ≤ C*(R/Z)^2 ∧ ‖M-a‖ ≤ C*R/Z^2

theorem parent_size (hc : 1 ≤ C) (hz : 1 ≤ Z) (hR : R ≤ 1) (ha : ‖a‖ ≤ 7/Z)
    (hm : ‖M-a‖ ≤ C*R/Z^2) : 2*‖M‖ ≤ amplitude C/Z := by
  have hp : 0 < Z := by linarith
  have hh : C*R/Z^2 ≤ C/Z := by
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (hR.trans hz) (by linarith))) hp.le
  unfold amplitude
  rw [mul_div_assoc,add_div]
  linarith [norm_le_norm_sub_add M a]

/-- Jointly, Lemma 2.3 and the two refined estimates in §8. The center
is arbitrary subject to its size, so neither choice of sign is excluded. -/
theorem Reading.lower_mark (h : Reading X f C r S)
    (hc : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (hw : 1 ≤ w)
    (hz : 1 ≤ Z) (hq : amplitude C / Z ≤ r) (ha : ‖a‖ ≤ 7/Z)
    (hR : 0 ≤ R) (hR' : R ≤ r) (hsmall : w*R/Z ≤ margin C r)
    (data : Parent X f a C w R Z) :
    S ≤ amplitude C / Z ∧
    ∀ t ∈ X, ‖log (f t)-a‖ ≤ overhead C / Z^2 * (R + min (w^2*R^2) (w*R)) ∧
      (log (f t)).re ≤ overhead C * min (1/Z^2) (w^2*R^2/Z^2) := by
  have hp : 0 < Z := by linarith
  have aux {M : ℂ} (hm : ‖M-a‖ ≤ C*R/Z^2) := parent_size hc hz (hR'.trans hr') ha hm
  have inputs (t : ℂ) (ht : t ∈ X) :
      ∃ M, Linked (f t) M C w ∧ M.re ≤ C*(R/Z)^2 ∧ ‖M‖ ≤ r/2 := by
    obtain ⟨M,hl,hb,hm⟩ := data t ht
    exact ⟨M,hl,hb,by linarith [aux hm]⟩
  rw [mul_div_assoc] at hsmall
  obtain ⟨hs,H⟩ := h.promote hc hr hr' hw (div_nonneg hR hp.le) hsmall inputs
  have bound : S ≤ amplitude C / Z := by
    obtain ⟨t,ht,he⟩ := h.attained
    obtain ⟨M,hl,hb,hm⟩ := data t ht
    obtain ⟨_,_,_,hu,_⟩ := H t ht _ hl hb (by linarith [aux hm])
    exact he ▸ hu.trans (aux hm)
  refine ⟨bound,?_⟩
  intro t ht
  obtain ⟨M,hl,hb,hm⟩ := data t ht
  obtain ⟨D,hpair,hd,_⟩ := H t ht _ hl hb (by linarith [aux hm])
  exact hpair.center hc hw hd hp hR hb (h.bend hs t ht) ((h.le ht).trans bound) hm

/-- B can be enlarged to cover any fixed-height starting constant.
The threshold for T is chosen last. -/
theorem Reading.reset (h : Reading X f C r S)
    (hc : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (hw : 1 ≤ w)
    (hz : 1 ≤ Z) (hq : amplitude C / Z ≤ r) (ha : ‖a‖ ≤ 7/Z)
    (hB : amplitude C ≤ B) (ht : 0 < T) (hT : 2*B/T ≤ r)
    (hR : 0 ≤ R) (hR' : R ≤ 2*B/T) (hsmall : w/(Z*T) ≤ margin C r / (2*B))
    (data : Parent X f a C w R Z) : S ≤ B/Z := by
  have hp : 0 < Z := by linarith
  have hb : 0 < 2*B := by linarith [amplitude_ge hc]
  have hs : w*R/Z ≤ margin C r := by
    rw [div_le_div_iff₀ (by positivity) hb] at hsmall
    calc
      _ ≤ w*(2*B/T)/Z := by gcongr
      _ = w*(2*B)/(Z*T) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hsmall
  exact (h.lower_mark hc hr hr' hw hz hq ha hR (hR'.trans hT) hs data).1.trans (by gcongr)

end LeanLibrary.MarkedLogTransfer

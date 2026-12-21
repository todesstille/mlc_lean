module

public import LeanLibrary.ComplexDynamics.SlidingCuts.Along

/-! SlidingCuts — Sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlidingCuts

open Complex Function Set Filter Metric Topology
open LeanLibrary.SquareLogarithm LeanLibrary.RayComplement LeanLibrary.RayReciprocity

local notation "J" => unitInterval
variable {P A L : J → ℂ} {H : J × J → ℂ} {x : ℂ}

structure Sides (P : J → ℂ) : Prop where
  low : (P 0).im < 0
  high : 0 < (P 1).im

theorem Sides.real_edge (hp : Sides P) (ha : Continuous A) (hr : ∀ s, (A s).im = 0) :
    Continuous (straight P ∘ A) ∧ ∀ s, Complex.exp (straight P (A s)) = ratio P (A s) := by
  have h₀ (s) : (P 0-A s).im ≠ 0 := by rw [sub_im,hr,sub_zero]; exact hp.low.ne
  have h₁ (s) : (P 1-A s).im ≠ 0 := by rw [sub_im,hr,sub_zero]; exact hp.high.ne'
  constructor
  · exact ((continuous_const.sub ha).clog (fun s => Or.inr (h₁ s))).sub
      ((continuous_const.sub ha).clog (fun s => Or.inr (h₀ s)))
  · intro s
    rw [straight,Complex.exp_sub,Complex.exp_log (by intro h; exact h₁ s (by rw [h,zero_im])),
      Complex.exp_log (by intro h; exact h₀ s (by rw [h,zero_im]))]
    rfl

theorem sheet (hp : Sides P) (hh : Continuous H) (hr : ∀ s, (H (0,s)).im = 0)
    (h₀ : ∀ p, P 0 ≠ H p) (h₁ : ∀ p, P 1 ≠ H p) :
    ∃ G : J × J → ℂ, Continuous G ∧ (∀ p, Complex.exp (G p) = ratio P (H p)) ∧
      ∀ s, G (0,s) = straight P (H (0,s)) := by
  let V := ratio P ∘ H
  have hv : Continuous V := (continuous_const.sub hh).div (continuous_const.sub hh)
    (fun p => sub_ne_zero.mpr (h₀ p))
  have hn (p) : V p ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (h₁ p)) (sub_ne_zero.mpr (h₀ p))
  let a (s : J) := H (0,s)
  let W (p : J × J) := V p / V (0,p.2)
  have hc : Continuous W := hv.div (hv.comp (continuous_const.prodMk continuous_snd))
    (fun p => hn (0,p.2))
  obtain ⟨L,hl,he,hz⟩ := square_lift hc (fun p => div_ne_zero (hn _) (hn _))
    (fun t => div_self (hn _))
  have ha : Continuous a := hh.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hb,hf⟩ := hp.real_edge ha hr
  refine ⟨fun p => L p + straight P (a p.2),hl.add (hb.comp continuous_snd),?_,?_⟩
  · intro p
    rw [Complex.exp_add,he,hf]
    exact div_mul_cancel₀ _ (hn _)
  · intro s; simp only [hz,zero_add,a]

/-- The two tips stay off the path. Only its endpoints are kept out of
the full deformation, so the path can cross intermediate cuts. -/
theorem slide (hc : Continuous P) (hp : Sides P) (hh : Continuous H)
    (hr : ∀ s, (H (0,s)).im = 0)
    (h₀ : ∀ p, P 0 ≠ H p) (h₁ : ∀ p, P 1 ≠ H p)
    (hi : ∀ t s, P t ≠ H (s,0)) (ho : ∀ t s, P t ≠ H (s,1))
    (hf : ∀ t s, P t ≠ H (1,s)) :
    actual P (H (0,0)) = straight P (H (0,0)) ↔
      actual P (H (0,1)) = straight P (H (0,1)) := by
  obtain ⟨G,hg,he,hb⟩ := sheet hp hh hr h₀ h₁
  have side (f : J → J × J) (hu : Continuous f) (hn : ∀ t s, P t ≠ H (f s)) :
      actual P (H (f 0)) = G (f 0) ↔ actual P (H (f 1)) = G (f 1) :=
    along hc (hh.comp hu) hn (hg.comp hu) (fun s => he (f s))
  rw [← hb,← hb]
  exact (side (fun s => (s,0)) (continuous_id.prodMk continuous_const) hi).trans
    ((side (fun s => (1,s)) (continuous_const.prodMk continuous_id) hf).trans
      (side (fun s => (s,1)) (continuous_id.prodMk continuous_const) ho).symm)

end LeanLibrary.SlidingCuts

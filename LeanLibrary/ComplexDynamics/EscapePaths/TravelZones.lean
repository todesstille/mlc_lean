module

public import LeanLibrary.ComplexDynamics.EscapePaths.Stretch

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

def joinedEnds (leftEnd rightEnd : ℝ → ℂ) (c : ℂ) (t : J) : ℂ :=
  if t.val < 1/2 then leftEnd (toward t.val)
  else if 1/2 < t.val then rightEnd (toward (1-t.val)) else c

@[simp] theorem joined_start : joinedEnds leftEnd rightEnd c 0 = leftEnd 0 := by
  norm_num [joinedEnds,toward]

@[simp] theorem joined_end : joinedEnds leftEnd rightEnd c 1 = rightEnd 0 := by
  norm_num [joinedEnds,toward]

theorem halfTime_eq (hd : 0 < d) (hx : x₀ < 1/2) :
    halfTime d x₀ = min (toward x₀) (d/2) := by
  have he : 0 < 1-2*x₀ := by linarith
  rcases le_total (2*x₀/d) (1-2*x₀) with h|h
  · rw [halfTime,max_eq_left h,toward,min_eq_left]
    apply (div_le_iff₀ he).mpr; linarith [(div_le_iff₀ hd).mp h]
  · rw [halfTime_full hd h,min_eq_right]
    exact (le_div_iff₀ he).mpr (by linarith [(le_div_iff₀ hd).mp h])

theorem travel_zones (hB : 0 < B) (hd : 2*B ≤ d)
    (hl : ∀ x ≥ B, ‖leftEnd x - c‖ ≤ ε) (hr : ∀ x ≥ B, ‖rightEnd x - c‖ ≤ ε)
    (t : J) :
    let x := travel d t
    let y := joinedEnds leftEnd rightEnd c t
    (x ∈ Icc 0 B ∧ y = leftEnd x) ∨ (d-x ∈ Icc 0 B ∧ y = rightEnd (d-x)) ∨
      (B ≤ x ∧ B ≤ d-x ∧ ‖y-c‖ ≤ ε) := by
  have hp : 0 < d := by linarith
  have hb : B ≤ d/2 := by linarith
  have hm := travel_range hp t
  dsimp only
  rcases lt_trichotomy t.val (1/2) with ht|ht|ht
  · have h : travel d t = min (toward t.val) (d/2) := by
      rw [travel,ite_eq_left ht.le,halfTime_eq hp ht]
    rw [joinedEnds,ite_eq_left ht]
    rcases le_total (toward t.val) B with hx|hx
    · have he := h.trans (min_eq_left (hx.trans hb))
      exact Or.inl ⟨⟨hm.1,he.symm ▸ hx⟩,congrArg leftEnd he.symm⟩
    exact Or.inr (Or.inr ⟨h.symm ▸ le_min hx hb,by rw [h]; linarith [min_le_right (toward t.val) (d/2)],hl _ hx⟩)
  · have he : travel d t = d/2 := by
      rw [travel,ite_eq_left ht.le,ht]
      exact halfTime_full hp (by norm_num; positivity)
    rw [joinedEnds,ht,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _),sub_self,norm_zero,he]
    exact Or.inr (Or.inr ⟨hb,by linarith,(norm_nonneg _).trans (hl B le_rfl)⟩)
  · have h : d - travel d t = min (toward (1-t.val)) (d/2) := by
      rw [travel,ite_eq_right ht.not_ge,sub_sub_cancel,halfTime_eq hp (by linarith)]
    rw [joinedEnds,ite_eq_right ht.not_gt,ite_eq_left ht]
    rcases le_total (toward (1-t.val)) B with hx|hx
    · have he := h.trans (min_eq_left (hx.trans hb))
      exact Or.inr (Or.inl ⟨⟨sub_nonneg.mpr hm.2,he.symm ▸ hx⟩,congrArg rightEnd he.symm⟩)
    exact Or.inr (Or.inr ⟨by linarith [h.trans_le (min_le_right _ _)],
      h.symm ▸ le_min hx hb,hr _ hx⟩)

end LeanLibrary.EscapePaths

module

public import TauCeti.Topology.JordanCurve.Path

public import LeanLibrary.ComplexDynamics.EscapePaths.SimpleArc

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

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}


/-- A locally injective closed path contains a Jordan subloop. -/
theorem shortest_loop (hc : Continuous q) (hl : IsLocallyInjective q) (he : q 0 = q 1) :
    ∃ x y : J, x < y ∧ q x = q y ∧ IsJordanCurve (range (q ∘ Icc.convexComb x y)) := by
  let S := {p : J × J | p.1 < p.2 ∧ q p.1 = q p.2}
  have hs : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x,y⟩ h
    change ¬ (x < y ∧ q x = q y) at h
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · exact mem_of_superset ((isOpen_ne_fun (hc.comp continuous_fst)
        (hc.comp continuous_snd)).mem_nhds (show q x ≠ q y from fun e => h ⟨hxy,e⟩))
        (fun _ hn h' => hn h'.2)
    · obtain ⟨U,hu,hx,hi⟩ := hl x
      exact mem_of_superset ((hu.prod hu).mem_nhds (show (x,x) ∈ _ from ⟨hx,hx⟩))
        (fun _ hm h' => h'.1.ne (hi hm.1 hm.2 h'.2))
    · exact mem_of_superset ((isOpen_lt continuous_snd continuous_fst).mem_nhds
        (show (x,y) ∈ _ from hyx)) (fun _ hm h' => h'.1.not_ge (le_of_lt hm))
  let length (p : J × J) := p.2.val - p.1.val
  obtain ⟨⟨x,y⟩,⟨hxy,hq⟩,hmin⟩ := hs.isCompact.exists_isMinOn
    ⟨(0,1),zero_lt_one,he⟩ (show Continuous length by unfold length; fun_prop).continuousOn
  let l := Icc.convexComb x y
  have hm : StrictMono l := by
    intro a b hab
    change (Icc.convexComb x y a).val < (Icc.convexComb x y b).val
    rw [Icc.coe_convexComb,Icc.coe_convexComb]
    nlinarith [mul_pos (sub_pos.mpr (show a.val < b.val from hab))
      (sub_pos.mpr (show x.val < y.val from hxy))]
  have hh (a b : J) (hab : a < b) (heq : q (l a) = q (l b)) : a = 0 ∧ b = 1 := by
    have h₁ := hmin (show (l a,l b) ∈ S from ⟨hm hab,heq⟩)
    change y.val - x.val ≤ (l b).val - (l a).val at h₁
    have h₂ : x.val ≤ (l a).val := Icc.le_convexComb hxy.le a
    have h₃ : (l b).val ≤ y.val := Icc.convexComb_le hxy.le b
    exact ⟨hm.injective (by rw [show l 0 = x from Icc.convexComb_zero _ _]; ext; linarith),
      hm.injective (by rw [show l 1 = y from Icc.convexComb_one _ _]; ext; linarith)⟩
  let p : Path (q x) (q x) := ⟨⟨q ∘ l,hc.comp (Icc.continuous_convexComb x y)⟩,
    by simp [l],by simp [l,hq]⟩
  refine ⟨x,y,hxy,hq,isJordanCurve_range_of_eq_or_eq_endpoints p ?_⟩
  intro a b heq
  rcases lt_trichotomy a b with h|h|h
  · exact Or.inr (Or.inl (hh a b h heq))
  · exact Or.inl h
  · exact Or.inr (Or.inr (hh b a h heq.symm).symm)

end LeanLibrary.EscapePaths

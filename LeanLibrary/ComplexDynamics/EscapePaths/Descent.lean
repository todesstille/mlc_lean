module

public import LeanLibrary.ComplexDynamics.EscapePaths.Link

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

/-- Data concerning only the dynamical plane and one moving support. -/
structure Support (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (W : ℕ → J → ℂ → ℂ) : Prop where
  family : Family F D G
  reads : Reads F D G E
  motion : TargetMotion E (target ∘ b) W
  closed : Meets W W 0 1
  corridors : Corridor F D G E (b 0) W

theorem TurnChoice.descend (h : TurnChoice F D k b a w c X)
    (s : Sheet F D) (d : DisksAt F D 1) (hs : Support F D G E b W) :
    ∃ z, turn z ∈ Fiber F D (target (b 0)) k ∧ Link G E W (k+1) k a z := by
  obtain ⟨r,δ,_,ha⟩ := h.exit.anchor s zero_lt_one
  obtain ⟨Y,τ,hi,hx⟩ := h.extendsRight
  have hc : c ∉ D := h.last ▸ h.exit.exit
  obtain ⟨B,hB⟩ := hs.corridors hi hx hc w r ha.safe.phase.pos δ ha.safe.phase.lower
  obtain ⟨n,_,j,m,f,hj,hf,h0,ht,he⟩ := h.select r ha.safe.phase.pos B 1
  obtain ⟨q,C,H,ho,hq,hq',hm,hh,hH,hL,h₁,h₂⟩ := hB j hj m
  have hd := ha.translate s m
  have hv : phaseMark F k (w+m) = c := by rw [phaseMark,comp_apply,turn_add_int]; exact h.last
  rw [← hv] at hH hq'
  obtain ⟨g,hg,hg0⟩ := hd.depart s d hm.cont ho hq'
  have hl := hL _ ht
  rw [← he] at hl
  have h₃ : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (f 1),
      G p.1 (p.2,H p.1 0 p.2) = laps W n p.1 1 p.2 := by
    simpa only [laps_one] using h₁ _ ht
  have H' := join_three s hs.family hs.reads hf (hs.motion.laps hs.closed n) hd hH hg hm
    ht hg0 hl h₃ (h₂ _ hg0) (W := W)
    (fun _ _ => Eventually.of_forall fun _ _ _ => by rw [laps_zero]) hh
  rw [h0] at H'
  exact ⟨g 1,by rw [← hq]; exact hg.fiber 1,H'⟩

end LeanLibrary.EscapePaths

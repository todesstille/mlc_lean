module

public import LeanLibrary.ComplexDynamics.EscapePaths.MovingOutlet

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

variable {σ : J → J} {Tₙ : ℕ → ℂ × ℂ → ℂ} {E₁ : ℕ → ℂ → Set ℂ}
variable {s : ℂ} {B₁ : ℕ → ℂ → ℂ}


/-- The limit need only be tested on points that leave the parent
domain in finite time. This avoids identifying the full immediate basin. -/
def Rejects (F : ℂ → ℂ) (D : Set ℂ) (U : ℂ → ℂ) (V K : Set ℂ) (s c : ℂ) :=
  ∀ w ∈ V, U w ∈ transient F D → target (s * w + c) ∉ K

/-- Construction of a marked child loop with a single motion for all
phase windows and exactly matching endpoints. Both sector signs work. -/
theorem MovingOutlet.child_loop (h : MovingOutlet U V G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D U V K s c)
    (ha : InvariantArc F D q σ) (hi : Injective q)
    (hF : Sheet F D) (hc : IsPreconnected D) (hd : Drift F A₀) (hn : deriv F 0 ≠ 0)
    (he : EndCharts F D) (p : BoundaryLoop D b) (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ht : Approach F D (transient F D) G E (b 0) W 0)
    (hv : OutSector F U V A₀) :
    ∃ b₁ W₁, BoundaryLoop K b₁ ∧ LogMotion E₁ b₁ W₁ ∧
      ∃ f H l C, Continuous f ∧ (∀ t, f t ∈ V ∧ U (f t) ∈ transient F D) ∧ f 1 = f 0 + 1 ∧
        NearPath 0 (U ∘ f) H ∧ ReturnTo 0 D G E H W l ∧
        (∀ a, LocalLift a Tₙ f C (resample B H)) ∧
        (∀ a, ∀ᶠ p in nearby a, C p.1 1 p.2 = C p.1 0 p.2 + 1) ∧
        ∀ t, ∃ u, b₁ t = s * f u + c ∧ ∀ n z, W₁ n t z = s * C n u z + B₁ n z := by
  obtain ⟨f,H,l,hf,hf₁,hs,hp,hR⟩ := ha.parent_path hi hF hc hd hn he p hg hr hw hm ht
    h.op h.analytic h.inj hv
  obtain ⟨C,hC,h₁,h₂⟩ := h.up hf (fun t => (hf₁ t).1) hs hp hR
  obtain ⟨b₁,W₁,hh,hl,hb⟩ := signed_motion h.sign (fun a => (hC a).path) hs h₁ h.offset h.shift
    (fun t => hj _ (hf₁ t).1 (hf₁ t).2) h₂
  exact ⟨b₁,W₁,hh,hl,f,H,l,C,hf,hf₁,hs,hp,hR,hC,h₁,hb⟩

end LeanLibrary.EscapePaths

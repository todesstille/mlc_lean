module

public import LeanLibrary.ComplexDynamics.EscapePaths.InvariantArc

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

variable {σ : J → J}

theorem InvariantArc.connected (h : InvariantArc F D q σ) (hi : Injective q) :
    IsPathConnected (range q)ᶜ := by
  let γ : Path (0:ℂ) 1 := ⟨⟨q,h.cont⟩,h.start,h.stop⟩
  exact h.cut.closed.isOpen_compl.isConnected_iff_isPathConnected.mp
    (γ.isConnected_compl_range_of_injective hi)

theorem InvariantArc.mark (h : InvariantArc F D q σ) (hi : Injective q)
    (s : Sheet F D) (hd : Drift F A₀) (hn : deriv F 0 ≠ 0) (hp : p ∉ D) :
    ∀ᶠ n : ℕ in atTop, ∃ Z, Reference F D (range q) Z ∧ History F D (Z 0 0) p (n+1) := by
  obtain ⟨_,hb⟩ := h.bounded hd
  obtain ⟨R,g,hr⟩ := s.retreat hd hn hb
  exact hr.marked s h.cut h.exterior hd (h.connected hi) (h.exterior.beyond hp)

/-- No preselected access in the outgoing coordinate is required.
The external track is needed only for the incoming cut of each end. -/
theorem InvariantArc.launch (h : InvariantArc F D q σ) (hi : Injective q)
    (s : Sheet F D) (hc : IsPreconnected D) (hd : Drift F A₀) (hn : deriv F 0 ≠ 0)
    (hf : EndCharts F D) (p : BoundaryLoop D b) (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1) (ha : turn a = 1)
    (ht : Approach F D (range q)ᶜ G E (b 0) W a)
    (hu : PassageLimit a U V G) (hv : OutSector F U V A₀) (htr : InTransit a V D G)
    (he : DeepRead D G E a) : Launch D G E W a := by
  have h1 : (1:ℂ) ∈ D := h.stop ▸ h.inside 1
  have hh := p.attachments s h.exterior hc h1 hf hg hr hw hm ha ht
  obtain ⟨_,_,hZ,hp⟩ := (h.mark hi s hd hn (p.outside 0)).exists
  exact hZ.launch s h.cut h.exterior (hg.at_root ha) hr p hw hm hh hp hd hu hv htr he

end LeanLibrary.EscapePaths

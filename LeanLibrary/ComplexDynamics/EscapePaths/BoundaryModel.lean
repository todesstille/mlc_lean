module

public import LeanLibrary.ComplexDynamics.EscapePaths.ShortEnds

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

variable {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ}
variable {Tₙ : ℕ → ℝ → ℂ → ℂ} {j₀ : ℤ} {σ : J → J}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

/-- Input from an ordinary petal, needed only at the two ends of the phase window. -/
def Ordinary (F : ℂ → ℂ) (D : Set ℂ) (A₀ : ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (a : ℂ) : Prop :=
  ∃ U V, PassageLimit a U V G ∧ OutSector F U V A₀ ∧ InTransit a V D G ∧ DeepRead D G E a

/-- All statements about the perturbed family refer to dynamical points.
In particular no choice of parameter endpoints, accesses or inverse histories
is needed here. -/
structure Perturbation (F : ℂ → ℂ) (D : Set ℂ) (A₀ : ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (W : ℕ → J → ℂ → ℂ) : Prop where
  family : Family F D G
  reads : Reads F D G E
  motion : TargetMotion E (target ∘ b) W
  closed : Meets W W 0 1
  tracks : Tracks F D G E (b 0) W
  ends : ∀ a : ℂ, a = -1 ∨ a = 1 → Ordinary F D A₀ G E a

theorem Perturbation.crossing (h : Perturbation F D A₀ G E b W)
    (s : Sheet F D) (d : DisksAt F D 1) (hc : IsPreconnected D)
    (hd : Drift F A₀) (hn : deriv F 0 ≠ 0) (hf : EndCharts F D)
    (hi : InvariantArc F D q σ) (hq : Injective q)
    (p : BoundaryLoop D b) (ht : Turns F D b) (hp : Physical E Pₙ) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ n) R := by
  have hs : Support F D G E b W :=
    ⟨h.family,h.reads,h.motion,h.closed,Passages.corridor (Tracks.passages h.tracks)⟩
  have launch (a : ℂ) (ha : a = -1 ∨ a = 1) : Launch D G E W a := by
    obtain ⟨_,_,hu,hv,htr,he⟩ := h.ends a ha
    refine hi.launch hq s hc hd hn hf p h.family h.reads h.motion h.closed ?_
      (Tracks.approach h.tracks ha hi) hu hv htr he
    rcases ha with rfl|rfl
    · exact turn_one_iff.mpr ⟨-1,by norm_num⟩
    exact turn_one_iff.mpr ⟨1,by norm_num⟩
  obtain ⟨_,hk,hc,_,hx⟩ := (launch _ (Or.inl rfl)).free
  obtain ⟨_,hm,hc',_,hy⟩ := (launch _ (Or.inr rfl)).free
  exact hs.uniform_boundary s d p ht hp hc hk hc' hm hx hy

theorem Perturbation.jordan (h : Perturbation F D A₀ G E b W)
    (s : Sheet F D) (d : DisksAt F D 1) (hj : IsJordanDomain D)
    (hd : Drift F A₀) (hn : deriv F 0 ≠ 0) (hf : EndCharts F D)
    (hi : InvariantArc F D q σ) (hq : Injective q)
    (p : BoundaryLoop D b) (hp : Physical E Pₙ) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ n) R :=
  h.crossing s d hj.isConnected.isPreconnected hd hn hf hi hq p (hf.turns s d hj p) hp

theorem Perturbation.quadratic (h : Perturbation lower lowerDomain A₀ G E b W)
    (hd : Drift lower A₀) (hi : InvariantArc lower lowerDomain q σ) (hq : Injective q)
    (p : Loop lowerDomain b) (hp : Physical E Pₙ) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ n) R :=
  h.crossing lower_sheet lower_disks lower_connected hd (by rw [lower_unit]; exact one_ne_zero)
    first_ends hi hq p.boundary (fun hv => first_turns p hv) hp

end LeanLibrary.EscapePaths

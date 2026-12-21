module

public import LeanLibrary.ComplexDynamics.EscapePaths.EndPassage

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

structure Exterior (F : ℂ → ℂ) (D S : Set ℂ) : Prop where
  beyond : Dᶜ ⊆ S
  back : ∀ z ∈ D, F z ∈ S → z ∈ S

theorem joinedEnds_mem (hl : ∀ x ≥ 0, leftEnd x ∈ S) (hr : ∀ x ≥ 0, rightEnd x ∈ S)
    (hc : c ∈ S) (t : J) : joinedEnds leftEnd rightEnd c t ∈ S := by
  unfold joinedEnds
  split
  next ht => exact hl _ (div_nonneg t.property.1 (by linarith))
  split
  next ht => exact hr _ (div_nonneg (sub_nonneg.mpr t.property.2) (by linarith))
  exact hc

variable {j₀ : ℤ}

theorem EndPassage.join (h : EndPassage D G E p W X c a r ε j₀ length Z q C)
    (hs : Exterior F D S) (hc : c ∉ D) (hl : LongTrack a c length Z leftEnd rightEnd)
    (h₁ : ∀ x ≥ 0, leftEnd x ∈ S) (h₂ : ∀ x ≥ 0, rightEnd x ∈ S) :
    JoinedNear a E S (slice X p j₀ a) (target p) (fun n => Z n 0) (tipOf W 0) := by
  have ha := mem_ball_self (x := a) h.tube.pos
  obtain ⟨ht,ho⟩ := h.tube.near hl
  have eq₀ : joinedEnds leftEnd rightEnd c 0 = slice X p j₀ a := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht.point 0) (h.start a ha) ?_
    exact Eventually.of_forall fun _ => by simp [uncurry]
  have eq₁ : joinedEnds leftEnd rightEnd c 1 = q 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (ht.point 1) ((h.motion.near a).point 0)
    simpa only [EventuallyEq,stretch_one] using h.terminal a ha
  have hmid : JoinedNear a E S (slice X p j₀ a) (q 0)
      (fun n => Z n 0) (tipOf C 0) := by
    refine ⟨_,_,ht,joinedEnds_mem h₁ h₂ (hs.beyond hc),eq₀,eq₁,?_⟩
    filter_upwards [ho,h.terminal a ha] with u hu he
    exact ⟨by simp,by simpa [tipOf] using he,hu⟩
  apply hmid.trans
  refine ⟨q,C,h.motion.near a,fun t => hs.beyond (h.outside t),rfl,h.anchor,?_⟩
  filter_upwards [h.motion.external a,h.meets.near a] with u hu he using ⟨rfl,he,hu⟩

/-- At a unit phase also keep the two limiting tails. The incoming
slice index n is in the physical logarithm, before the phase shift. -/
def Approach (F : ℂ → ℂ) (D S : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (p : ℂ) (W : ℕ → J → ℂ → ℂ) (a : ℂ) : Prop :=
  ∀ {Y X c τ}, Inverse F D Y → RightInverse F D Y X c τ → c ∉ D →
    ∀ᶠ n : ℕ in atTop, ∃ x : ℕ → ℂ → ℂ,
      Tendsto (uncurry x) (nearby a) (𝓝 (X (p+n))) ∧
      (∀ᶠ u in nearby a, G u.1 (u.2,x u.1 u.2) = W u.1 0 u.2) ∧
      JoinedNear a E S (X (p+n)) (target p) x (tipOf W 0)

end LeanLibrary.EscapePaths

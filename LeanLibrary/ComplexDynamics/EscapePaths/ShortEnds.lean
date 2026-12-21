module

public import LeanLibrary.ComplexDynamics.EscapePaths.JordanTransfer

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

theorem EndPassage.short_ends (h : EndPassage D G E p W X c a r ε j₀ length Tₙ b C)
    (ht : LongTrack a c length Tₙ leftEnd rightEnd) (he : 0 < ε)
    (x : ℝ) (hx : 0 ≤ x) :
    leftEnd x ∈ ball c (2*ε) ∧ rightEnd x ∈ ball c (2*ε) := by
  have hb : 0 < x+1 := by linarith
  obtain ⟨u,hf,hg,hs,hl,hr⟩ := ((ht.first _ hb _ (half_pos he)).and
    ((ht.last _ hb _ (half_pos he)).and ((tendsto_fst.eventually h.small).and
      ((tendsto_fst.eventually (ht.growing.eventually (eventually_ge_atTop x))).and
        (tendsto_snd.eventually (eventually_mem_set.mpr
          (closedBall_mem_nhds a (show 0 < 2*r from mul_pos two_pos h.tube.pos)))))))).exists
  have close (v w : ℂ) (h₁ : ‖v-w‖ ≤ ε/2) (h₂ : ‖v-c‖ ≤ ε) : w ∈ ball c (2*ε) := by
    rw [← dist_eq_norm] at h₁ h₂
    exact mem_ball.mpr ((dist_triangle_left w c v).trans_lt (by linarith))
  have hm : x ∈ Icc (0:ℝ) (x+1) := ⟨hx,by linarith⟩
  exact ⟨close _ _ (hf x hm) (hs x ⟨hx,hl⟩ _ hr), close _ _ (hg x hm)
    (hs _ ⟨sub_nonneg.mpr hl,sub_le_self _ hx⟩ _ hr)⟩

/-- At integral phases we retain the limiting profiles of the long tracks.
Their disjointness from a particular invariant arc is automatic. -/
def Tracks (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (p : ℂ) (W : ℕ → J → ℂ → ℂ) : Prop :=
  ∀ {Y X c τ}, Inverse F D Y → RightInverse F D Y X c τ → c ∉ D →
    ∀ a : ℂ, ∀ r > 0, ∀ ε > 0, ∀ᶠ j : ℤ in atTop, ∀ m : ℤ,
      ∃ length Tₙ q C, EndPassage D G E p W X c (a+m) r ε (j-m) length Tₙ q C ∧
        (a + m = -1 ∨ a + m = 1 → ∃ l u, LongTrack (a+m) c length Tₙ l u)

theorem Tracks.passages (h : Tracks F D G E p W) : Passages F D G E p W := by
  intro Y X c τ i z hc a r hr ε he
  filter_upwards [h i z hc a r hr ε he] with j hj m
  obtain ⟨l,Tₙ,q,C,e,_⟩ := hj m
  exact ⟨l,Tₙ,q,C,e⟩

theorem Tracks.approach (h : Tracks F D G E p W) (ha : a = -1 ∨ a = 1)
    (hi : InvariantArc F D q σ) : Approach F D (range q)ᶜ G E p W a := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, a = (m:ℂ) := by
    rcases ha with rfl|rfl
    · exact ⟨-1,by norm_num⟩
    exact ⟨1,by norm_num⟩
  apply approach_of_tracks hi.exterior
  intro Y X c τ i z hc
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp hi.cut.closed.isOpen_compl c (hi.exterior.beyond hc)
  filter_upwards [h i z hc m 1 one_pos (δ/2) (half_pos hd)] with j hj
  have H := hj 0
  simp only [Int.cast_zero,add_zero,sub_zero] at H
  obtain ⟨l,Tₙ,b,C,e,hh⟩ := H
  obtain ⟨u,v,ht⟩ := hh ha
  have hp := e.short_ends ht (half_pos hd)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hp
  exact ⟨_,_,_,_,_,_,_,_,e,ht,fun x hx => hδ (hp x hx).1,fun x hx => hδ (hp x hx).2⟩

end LeanLibrary.EscapePaths

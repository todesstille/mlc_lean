module

public import LeanLibrary.ComplexDynamics.EscapePaths.Splice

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

def follow (C W : ℕ → J → ℂ → ℂ) (n : ℕ) := splice (C n) (W n)

theorem NearPath.splice (h : NearPath a b C) (h' : NearPath a f W) (he : b 1 = f 0)
    (hp : ∀ᶠ p in nearby a, C p.1 1 p.2 = W p.1 0 p.2) :
    NearPath a (EscapePaths.splice b f) (follow C W) := by
  refine ⟨splice_cont h.cont h'.cont he,?_,?_,?_⟩
  · filter_upwards [h.hol,h'.hol] with p hc hw t
    unfold follow EscapePaths.splice
    split
    · exact hc _
    · exact hw _
  · obtain ⟨R,hR,hh⟩ := h.joint
    obtain ⟨r,hr,hg⟩ := h'.joint
    obtain ⟨d,hd,h₀⟩ := near_disk hp
    refine ⟨min R (min r d),by positivity,?_⟩
    filter_upwards [hh,hg,h₀] with n hn hm hs
    exact splice_joint (hn.mono (prod_mono_right (ball_subset_ball (min_le_left _ _))))
      (hm.mono (prod_mono_right (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))))
      (fun z hz => hs z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz))
  · intro ε hε
    filter_upwards [h.limit _ hε,h'.limit _ hε] with p hc hw t
    unfold follow EscapePaths.splice
    split
    · exact hc _
    · exact hw _

def tipOf (W : ℕ → J → ℂ → ℂ) (t : J) (n : ℕ) := W n t

/-- Connectivity of moving external points. Both limiting endpoints
and exact germs at the root are retained. -/
def JoinedNear (a : ℂ) (E : ℕ → ℂ → Set ℂ) (S : Set ℂ)
    (v w : ℂ) (x y : ℕ → ℂ → ℂ) :=
  ∃ q C, NearPath a q C ∧ (∀ t, q t ∈ S) ∧ q 0 = v ∧ q 1 = w ∧
    ∀ᶠ p in nearby a, C p.1 0 p.2 = x p.1 p.2 ∧ C p.1 1 p.2 = y p.1 p.2 ∧
      ∀ t, C p.1 t p.2 ∈ E p.1 p.2

variable {x y z : ℕ → ℂ → ℂ}

theorem JoinedNear.trans (h : JoinedNear a E S u v x y) (h' : JoinedNear a E S v w y z) :
    JoinedNear a E S u w x z := by
  obtain ⟨b,C,hc,hb,h0,h1,he⟩ := h
  obtain ⟨f,W,hw,hf,h0',h1',he'⟩ := h'
  have hm := hc.splice hw (h1.trans h0'.symm)
    ((he.and he').mono fun _ hp => hp.1.2.1.trans hp.2.1.symm)
  refine ⟨_,_,hm,?_,by simpa using h0,by simpa using h1',?_⟩
  · intro t
    unfold splice
    split
    · exact hb _
    · exact hf _
  · filter_upwards [he,he'] with p hh hg
    unfold follow
    rw [splice_start,splice_end]
    refine ⟨hh.1,hg.2.1,fun t => ?_⟩
    unfold splice
    split
    · exact hh.2.2 _
    · exact hg.2.2 _

end LeanLibrary.EscapePaths

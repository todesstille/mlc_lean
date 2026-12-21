module

public import LeanLibrary.ComplexDynamics.EscapePaths.LargeSide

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


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}

variable {Z₁ : ℂ → ℂ} {b₀ : ℂ} {σ : J → J}

open LeanLibrary.SectorReflection
open scoped ComplexConjugate
local notation "east" => Filter.comap Complex.re atTop


theorem signed_large (h : Sheet F D) (hs : s = 1 ∨ s = -1)
    (hg : AnalyticOnNhd ℂ g (side s 0)) (hm : MapsTo g (side s 0) D)
    (he : ∀ t ∈ side s 0, F (g t) = target (s*t)) : LogSheet F D g s s 0 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
    ((h.hol 0 h.inside).continuousAt.preimage_mem_nhds
      (ball_mem_nhds (F 0) zero_lt_one))
  refine ⟨hs,le_rfl,hg,hm,he,δ,hδ,?_⟩
  intro t ht
  by_contra! hlt
  have hp := mem_ball.mp (hh (mem_ball_zero_iff.mpr hlt))
  rw [h.fixed,dist_zero_right,he t ht,target_norm,Real.exp_lt_one_iff] at hp
  have : 0 < (s*t).im := ht
  exact not_lt_of_ge (by positivity) hp

theorem signed_right_pos (h : SignedRight F D 1 g A v r) :
    RightInverse F D g A v r := by
  exact ⟨h.hol,h.inside,fun t ht => by simpa using h.right t ht,
    by simpa [side,high] using h.agree,h.limit⟩

theorem signed_right_neg (h : SignedRight F D (-1) (mirror g) A v r) :
    RightInverse (mirror F) (flip D) g (mirror A) (conj v) r := by
  have h₀ : flip (far r) = far r := by ext1 z; simp [flip,far]
  have hh (t) (ht : t ∈ far r) : conj t ∈ far r := by simpa [far] using ht
  have he : Tendsto (conj : ℂ → ℂ) east east := by
    apply tendsto_comap_iff.mpr
    change Tendsto (fun z : ℂ => (conj z).re) east atTop
    simp only [conj_re]
    exact tendsto_comap
  refine ⟨by rw [← h₀]; exact flip_hol h.hol (far_open _),?_,?_,?_,
    continuous_conj.continuousAt.tendsto.comp (h.limit.comp he)⟩
  · intro t ht
    simpa [flip,mirror] using h.inside (hh _ ht)
  · intro t ht
    simp only [mirror,conj_conj,h.right _ (hh _ ht),neg_one_mul,target,neg_neg,
      mirror_rotation,angleMirror]
  intro t ht
  have hs : conj t ∈ side (-1) 0 := by simpa [side,high] using ht.2
  simp only [mirror,h.agree ⟨hh t ht.1,hs⟩,conj_conj]

end LeanLibrary.EscapePaths

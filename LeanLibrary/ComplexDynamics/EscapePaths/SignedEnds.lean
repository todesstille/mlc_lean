module

public import LeanLibrary.ComplexDynamics.EscapePaths.LargeInduction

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


/-- The rightward extension is read in the orientation of the passage.
For the opposite sign both the input and the output are reflected. -/
theorem Port.ends_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (hb : BranchEnds F D U)
    (hi : InvariantArc F D q σ) :
    let V := component (filledDomain F D Y U L s c)
    (s = 1 → EndCharts X V) ∧ (s = -1 → EndCharts (mirror X) (flip V)) := by
  constructor
  · intro h₁ g hg
    subst s
    have hg' := signed_large h.sheet h.sign (g := g)
      (by simpa [side,high] using hg.hol)
      (by simpa [side,high] using hg.inside)
      (by simpa [side,high] using hg.right)
    obtain ⟨A,B,Z,R,v,δ,k,m,hw⟩ := h.wing_reading_planar hs hb hi hg'
    exact ⟨_,_,_,hw.outside h,signed_right_pos (hw.east h hg')⟩
  intro h₁ g hg
  subst s
  have hh (t) (ht : t ∈ side (-1) 0) : conj t ∈ high 0 := by
    simpa [side,high] using ht
  have hg' := signed_large h.sheet h.sign (g := mirror g)
    (by simpa [flip,high,side] using flip_hol hg.hol (high_open 0))
    (fun t ht => hg.inside (hh _ ht))
    (by
      intro t ht
      have hh' := congrArg (conj : ℂ → ℂ) (hg.right _ (hh t ht))
      simpa [mirror,target,mirror_rotation,angleMirror] using hh')
  obtain ⟨A,B,Z,R,v,δ,k,m,hw⟩ := h.wing_reading_planar hs hb hi hg'
  exact ⟨_,_,_,by simpa only [flip,mem_preimage,conj_conj] using hw.outside h,
    signed_right_neg (hw.east h hg')⟩

theorem Port.ends (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hl : SmallEnds F D)
    (hi : InvariantArc F D q σ) (hU : InletDecay U) :
    let V := component (filledDomain F D Y U L s c)
    (s = 1 → EndCharts X V) ∧ (s = -1 → EndCharts (mirror X) (flip V)) :=
  Port.ends_planar h hs.planar (h.charts.branch_ends hU hs hd hl) hi

end LeanLibrary.EscapePaths

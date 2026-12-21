module

public import LeanLibrary.ComplexDynamics.EscapePaths.WingBranch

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


/-- The different inverse extends to the whole far right half-plane,
and also controls the vertical logarithmic end on the chosen side. -/
theorem OtherBranch.full (h : OtherBranch F D U A η₀ r)
    (d : PassageCharts F D Y U L A₀) (hU : InletDecay U)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hl : SmallEnds F D) :
    ∃ B R b, FullBranch F D U A B η₀ r R b := by
  obtain ⟨δ,hδ,hi,T,hT,hg⟩ := hs.punctured hd
  obtain ⟨R,hR,ha,hm,he,hu⟩ := d.clock_wing hU h.sign r h.nonneg T hδ
  obtain ⟨u,h₁,h₂⟩ := quadrant_point h.sign (h.nonneg.trans hR.le)
  have hx : u ∈ quadrant η₀ r := ⟨h₂.1,side_mono hR.le h₂.2⟩
  have hw : u ∈ wing η₀ R := Or.inl h₁
  have hn : δ ≤ ‖A u‖ := by
    by_contra! hlt
    apply h.other _ hx
    exact hi (mem_closedBall_zero_iff.mpr hlt.le) (ball_subset_closedBall (hu hw))
      ((h.value u hx).trans (d.end_eq _ hx.1).symm)
  obtain ⟨g,hg',hg₀⟩ := hg _ (hm hw) _ (h.inside hx)
    ((h.value _ hx).trans (he _ hw).symm) hn
  obtain ⟨b,hb,hb'⟩ := hl hg'
  let B := g ∘ nextLog A₀ U
  have hB : AnalyticOnNhd ℂ B (wing η₀ R) := hg'.hol.comp ha hm
  have hi' := hg'.inside.comp hm
  have hh (t) (ht : t ∈ wing η₀ R) : F (B t) = U (t+1) := by
    rw [show B t = g (nextLog A₀ U t) from rfl,hg'.right _ (hm ht),one_mul,he t ht]
  refine ⟨B,R,b,hR,hb,hB,hi',hh,(hb' 1).comp (d.below hU),?_⟩
  refine hs.agree_on (overlap_connected h.sign h.nonneg hR.le) ⟨hx,hw⟩
    (hB.continuousOn.mono inter_subset_right) (h.hol.continuousOn.mono inter_subset_left)
    (hi'.mono_left inter_subset_right) (h.inside.mono_left inter_subset_left)
    ?_ (fun _ ht => (hh _ ht.2).trans (h.value _ ht.1).symm) hg₀
  intro t ht
  rw [comp_apply,hh _ ht.2,← he _ ht.2,← one_mul (nextLog _ _ _)]
  exact side_regular (Or.inl rfl) (Or.inr rfl) hT (hm ht.2)


def BranchEnds (F : ℂ → ℂ) (D : Set ℂ) (U : ℂ → ℂ) : Prop :=
  ∀ {A η₀ r}, OtherBranch F D U A η₀ r → ∃ B R b, FullBranch F D U A B η₀ r R b

theorem PassageCharts.branch_ends (h : PassageCharts F D Y U L A₀) (hU : InletDecay U)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hl : SmallEnds F D) : BranchEnds F D U :=
  fun {_ _ _} hA => hA.full h hU hs hd hl

end LeanLibrary.EscapePaths

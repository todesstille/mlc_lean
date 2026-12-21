module

public import LeanLibrary.ComplexDynamics.EscapePaths.ZeroSide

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


theorem LogSheet.at_zero (hg : LogSheet X V g 1 (-1) r) (hs : s = 1 ∨ s = -1) :
    LogSheet X V (fun t => g (s*t)) s (-s) r := by
  obtain ⟨δ,hδ,hl⟩ := hg.away
  have hh (t) (ht : t ∈ side (-s) r) : s*t ∈ side (-1) r := by
    simpa [side] using ht
  refine ⟨by rcases hs with rfl|rfl <;> simp,hg.nonneg,fun t ht =>
    (hg.hol _ (hh _ ht)).comp (f := fun t => s*t) (analyticAt_const.fun_mul analyticAt_id),
    fun _ ht => hg.inside (hh _ ht),fun _ ht => ?_,δ,hδ,fun _ ht => hl _ (hh _ ht)⟩
  rw [hg.right _ (hh _ ht),one_mul]

theorem below_orientation (hs : s = 1 ∨ s = -1) (T : ℝ) :
    Tendsto (fun z => s*z) (belowStrip T) (sideStrip (-s) T) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_,tendsto_principal.mpr ?_⟩
  · have hh : Tendsto Complex.im (belowStrip T) atBot :=
      tendsto_comap.mono_left inf_le_left
    have he : (fun z : ℂ => (-s*z).im) ∘ (fun z => s*z) = fun z : ℂ => -z.im := by
      ext1 z; rcases hs with rfl|rfl <;> simp
    rw [he]; exact tendsto_neg_atBot_atTop.comp hh
  have hh : ∀ᶠ z in belowStrip T, |z.re| ≤ T :=
    (show ∀ᶠ z in 𝓟 {t : ℂ | |t.re| ≤ T}, |z.re| ≤ T from
      mem_principal.mpr Subset.rfl).filter_mono inf_le_right
  filter_upwards [hh] with z hz
  rcases hs with rfl|rfl <;> simpa

/-- All nonprincipal small logarithmic ends propagate. No assertion
about injectivity of a full immediate basin boundary is needed. -/
theorem Port.small_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (hb : BranchEnds F D U)
    (hi : InvariantArc F D q σ) :
    SmallEnds X (component (filledDomain F D Y U L s c)) := by
  intro g r hg
  have hg' := hg.at_zero h.sign
  obtain ⟨A,B,Z,R,v,δ,k,m,hw⟩ := h.wing_reading_planar hs hb hi hg'
  refine ⟨_,hw.outside h,fun T => ?_⟩
  have hh := (hw.vertical hg' h.sheet.bd T).comp (below_orientation h.sign T)
  rcases h.sign with rfl|rfl <;> simpa only [comp_def,one_mul,neg_one_mul,neg_neg] using hh

theorem Port.small (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hl : SmallEnds F D)
    (hi : InvariantArc F D q σ) (hU : InletDecay U) :
    SmallEnds X (component (filledDomain F D Y U L s c)) :=
  Port.small_planar h hs.planar (h.charts.branch_ends hU hs hd hl) hi

end LeanLibrary.EscapePaths

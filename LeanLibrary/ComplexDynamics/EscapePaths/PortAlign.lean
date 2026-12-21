module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortSuffix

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


theorem Port.align (h : Port F D Y U L s c A₀ X)
    (hg : ContinuousOn g (high 0))
    (hm : MapsTo g (high 0) (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ high 0, X (g t) = 1 + turn t)
    (hf : EndSuffix F D U Z A s r z v n) (hu : u ∈ high r) (hw : w ∈ outlet L)
    (hi : g u = target (s*w+c)) (hh : History F D (Y w) (A u) k) (hp : p ∈ high r) :
    ∃ b ∈ outlet L, g p = target (s*b+c) ∧ ∃ j, History F D (Y b) (A p) j := by
  let K := segment ℝ u p
  have hk : K ⊆ high r := (high_convex r).segment_subset hu hp
  have hk' : K ⊆ high 0 := hk.trans (high_mono hf.pos.le)
  have hK : IsCompact K := by
    rw [show K = _ from (Path.range_segment u p).symm]
    exact isCompact_range (Path.segment u p).continuous
  obtain ⟨B,hB,hY,i,hB₀,hH⟩ := h.charts.develop (high_open r) (simply_high r) hu hf.hol
    hf.off hf.unramified hw hh hK hk
  let T (t : ℂ) := target (s * B t + c)
  have hc : ContinuousOn T K :=
    target_cont.comp_continuousOn ((continuousOn_const.mul hB.continuousOn).add continuousOn_const)
  have ha := h.agree (convex_segment u p).isPreconnected (left_mem_segment ℝ u p)
    hk' (hg.mono hk') (hm.mono_left hk') (fun t ht => he _ (hk' ht)) hc
    (by dsimp [T]; rw [hB₀,signed_minus h.sign,hi])
    (fun t ht => ⟨_,hY ht,_,hf.inside (hk ht),_,rfl,(hH _ ht).append (hf.suffix _ (hk ht)),
      (hf.value _ (hk ht)).symm⟩)
  have h₁ : p ∈ K := right_mem_segment ℝ u p
  exact ⟨B p,hY h₁,(ha h₁).symm,_,hH _ h₁⟩

end LeanLibrary.EscapePaths

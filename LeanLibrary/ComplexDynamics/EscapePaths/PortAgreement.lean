module

public import LeanLibrary.ComplexDynamics.EscapePaths.FreeEnd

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


/-- A reading on the central component, with its values fixed on every
finite passage even when that passage lives on a different component. -/
structure Port (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (s c A₀ : ℂ) (X : ℂ → ℂ) : Prop where
  charts : PassageCharts F D Y U L A₀
  sign : s = 1 ∨ s = -1
  sheet : Sheet X (component (filledDomain F D Y U L s c))
  value : ∀ v p, recorded F D Y U L s c v p → X v = p

theorem Port.read (h : Port F D Y U L s c A₀ X)
    (hv : v ∈ component (filledDomain F D Y U L s c)) (hn : X v ≠ 0) :
    recorded F D Y U L s c v (X v) := by
  have hv' : v ∈ filledDomain F D Y U L s c := connectedComponentIn_subset _ _ hv
  obtain ⟨p,hp⟩ := (mem_insert_iff.mp hv').resolve_left
    (show v ≠ 0 by rintro rfl; exact hn h.sheet.fixed)
  rw [h.value v p hp]
  exact hp

theorem Port.regular {P : ℂ → ℂ} (h : Port F D Y U L s c A₀ X)
    (hc : IsPreconnected K) (hu : u ∈ K) (hk : MapsTo P K regular_values)
    (hg : ContinuousOn g K) (hm : MapsTo g K (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ K, X (g t) = P t)
    (ha : ContinuousOn A K) (hi : A u = g u)
    (hh : ∀ t ∈ K, recorded F D Y U L s c (A t) (P t)) : EqOn A g K := by
  have hs : MapsTo A K (filledDomain F D Y U L s c) :=
    fun t ht => Or.inr ⟨_,hh t ht⟩
  have hv := in_component hs ha hc hu (by rw [hi]; exact hm hu)
  let _ := isPreconnected_iff_preconnectedSpace.mp hc
  have hx := h.sheet.agree_on_path (t₀ := (⟨u,hu⟩ : K)) (continuousOn_iff_continuous_domRestrict.mp ha)
    (continuousOn_iff_continuous_domRestrict.mp hg) (fun t => hv t.property) (fun t => hm t.property)
    (fun t => hk t.property) (fun t => h.value _ _ (hh _ t.property))
    (fun t => he _ t.property) hi
  exact fun t ht => congrFun hx ⟨t,ht⟩

theorem Port.agree (h : Port F D Y U L s c A₀ X)
    (hc : IsPreconnected K) (hu : u ∈ K) (hk : K ⊆ high 0)
    (hg : ContinuousOn g K) (hm : MapsTo g K (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ K, X (g t) = 1 + turn t)
    (ha : ContinuousOn A K) (hi : A u = g u)
    (hh : ∀ t ∈ K, recorded F D Y U L s c (A t) (1 + turn t)) : EqOn A g K :=
  h.regular (P := fun t => 1 + turn t) hc hu (fun _ ht => one_plus_regular (hk ht))
    hg hm he ha hi hh

end LeanLibrary.EscapePaths

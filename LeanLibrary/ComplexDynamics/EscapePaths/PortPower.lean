module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortDegree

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


theorem Port.two_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (ht : ∀ a ∈ D, Two F a)
    (hn : deriv X 0 ≠ 0) (v : ℂ) (hv : v ∈ component (filledDomain F D Y U L s c)) :
    Two X v := by
  rcases eq_or_ne v 0 with rfl|hn'
  · obtain ⟨W,hW,hI⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
      (h.sheet.hol _ hv)).mpr hn
    exact ⟨W,hW,fun _ hx _ hy _ _ hi _ => Or.inl (hI hx hy hi)⟩
  have hh : v ∈ filledDomain F D Y U L s c := connectedComponentIn_subset _ _ hv
  obtain ⟨_,hr⟩ := (mem_insert_iff.mp hh).resolve_left hn'
  exact h.degree_planar hs ht hr

theorem Port.two (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (ht : ∀ a ∈ D, Two F a)
    (hn : deriv X 0 ≠ 0) (v : ℂ) (hv : v ∈ component (filledDomain F D Y U L s c)) :
    Two X v :=
  Port.two_planar h hs.planar ht hn v hv

/-- The uniform power disks at 1 propagate with no loss in valence
to either sign of the next passage. -/
theorem Port.disks {σ : J → J} (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (hd : DisksAt F D 1) (ht : ∀ a ∈ D, Two F a)
    (ha : InvariantArc F D q σ) (ho : IsOpen (filledDomain F D Y U L s c))
    (hn : deriv X 0 ≠ 0) :
    DisksAt X (component (filledDomain F D Y U L s c)) 1 :=
  h.sheet.critical_disks (h.critical hs hd ha.closed_post ho) (h.two hs ht hn)

end LeanLibrary.EscapePaths

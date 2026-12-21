module

public import LeanLibrary.ComplexDynamics.EscapePaths.FixedSigns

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

/-- Only the cut, not the domain of the dynamical sheet, is removed
from the target. In particular this works on the domain boundary. -/
structure Cut (K : Set ℂ) : Prop where
  path : IsPathConnected K
  closed : IsClosed K
  zero : (0:ℂ) ∈ K
  one : (1:ℂ) ∈ K

theorem Cut.regular (h : Cut K) (hz : target v ∉ closure K) :
    target v ∈ regular_values :=
  ⟨Complex.exp_ne_zero _,fun he => hz (he.symm ▸ subset_closure h.one)⟩

structure OverCut (F : ℂ → ℂ) (D K : Set ℂ) (u : ℂ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (outer K u)
  inside : MapsTo g (outer K u) D
  right : ∀ z ∈ outer K u, F (g z) = target z

theorem Sheet.cut_lift (s : Sheet F D) (h : Cut K) (hu : target u ∉ closure K)
    (hv : v ∈ D) (he : F v = target u) :
    ∃ g, OverCut F D K u g ∧ g u = v := by
  classical
  let S := outer K u
  let A := D.indicator F
  have ha : u ∈ S := mem_connectedComponentIn hu
  let _ : SimplyConnectedSpace S :=
    (log_exterior isClosed_closure h.path.isConnected.isPreconnected.closure
      (subset_closure h.zero) hu).simplyConnectedSpace
  let _ : LocallyPathConnectedSpace S := (outer_open K u).locallyPathConnectedSpace
  let p : C(S,regular_values) :=
    ⟨fun z => ⟨target z,h.regular (outer_avoids z.property)⟩,
      (target_cont.comp continuous_subtype_val).subtype_mk _⟩
  have h₀ : A v = target u := (indicator_of_mem hv F).trans he
  have hh : v ∈ A ⁻¹' regular_values := show A v ∈ regular_values from h₀.symm ▸ h.regular hu
  obtain ⟨H,⟨he',hp⟩,_⟩ :=
    (s.cover.isCoveringMap_restrictPreimage regular_values).existsUnique_continuousMap_lifts
      p ⟨u,ha⟩ ⟨v,hh⟩ (Subtype.ext h₀)
  let g (z : ℂ) := if hz : z ∈ S then (H ⟨z,hz⟩).val else 0
  have hg (z : ℂ) (hz : z ∈ S) : g z = (H ⟨z,hz⟩).val := dite_eq_left hz
  have hi : MapsTo g S D := fun z hz => (hg z hz).symm ▸ s.on_cover (H ⟨z,hz⟩).property
  refine ⟨g,⟨?_,hi,?_⟩,(hg u ha).trans (congrArg Subtype.val he')⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show S.domRestrict g = Subtype.val ∘ H from funext fun z => hg z z.property]
    exact continuous_subtype_val.comp H.continuous
  · intro z hz
    rw [← indicator_of_mem (hi hz) F,hg z hz]
    exact congrArg Subtype.val (congrFun hp ⟨z,hz⟩)

end LeanLibrary.EscapePaths

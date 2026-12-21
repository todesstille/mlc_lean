module

public import LeanLibrary.ComplexDynamics.EscapePaths.CompactRatio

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

/-- No boundedness of the source is required in §3.1. In particular
this lifting step may also be used for the initial polynomial. -/
structure RegularCover (F : ℂ → ℂ) (D : Set ℂ) : Prop where
  cover : IsCoveringMapOn (D.indicator F) regular_values
  hol : AnalyticOnNhd ℂ (D.indicator F) (D.indicator F ⁻¹' regular_values)

theorem Sheet.regular_cover (s : Sheet F D) : RegularCover F D :=
  ⟨s.cover,s.cover_analytic⟩

theorem RegularCover.lift (s : RegularCover F D) (ho : IsOpen Ω) (hs : IsSimplyConnected Ω)
    (hu : u ∈ Ω) (hg : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω regular_values)
    (hv : v ∈ D) (he : F v = g u) :
    ∃ Y : ℂ → ℂ, AnalyticOnNhd ℂ Y Ω ∧ Y u = v ∧ MapsTo Y Ω D ∧
      ∀ z ∈ Ω, F (Y z) = g z := by
  classical
  let _ := hs.simplyConnectedSpace
  let _ : LocallyPathConnectedSpace Ω := ho.locallyPathConnectedSpace
  let A := D.indicator F
  let P : C(Ω,regular_values) := ⟨fun z => ⟨g z,hm z.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).subtype_mk _⟩
  have ha : A v = g u := (indicator_of_mem hv F).trans he
  have hb : v ∈ A ⁻¹' regular_values := show A v ∈ regular_values from ha.symm ▸ hm hu
  obtain ⟨H,⟨he',hp⟩,_⟩ :=
    (s.cover.isCoveringMap_restrictPreimage regular_values).existsUnique_continuousMap_lifts
      P ⟨u,hu⟩ ⟨v,hb⟩ (Subtype.ext ha)
  let Y (z : ℂ) := if hz : z ∈ Ω then (H ⟨z,hz⟩).val else 0
  have hY (z : ℂ) (hz : z ∈ Ω) : Y z = (H ⟨z,hz⟩).val := dite_eq_left hz
  have hc : ContinuousOn Y Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show Ω.domRestrict Y = Subtype.val ∘ H from funext fun z => hY z z.property]
    exact continuous_subtype_val.comp H.continuous
  have hr (z : ℂ) (hz : z ∈ Ω) : A (Y z) = g z := by
    rw [hY z hz]
    exact congrArg Subtype.val (congrFun hp ⟨z,hz⟩)
  have hi : MapsTo Y Ω D := by
    intro z hz
    by_contra hn
    exact (hm hz).1 ((hr z hz).symm.trans (indicator_of_notMem hn F))
  exact ⟨Y,analytic_lift ho s.cover s.hol hg hm hc hr,
    (hY u hu).trans (congrArg Subtype.val he'),hi,
    fun z hz => (indicator_of_mem (hi hz) F).symm.trans (hr z hz)⟩

structure Backward (F : ℂ → ℂ) (D : Set ℂ) (ξ : ℕ → ℂ) : Prop where
  inside : ∀ n, ξ (n+1) ∈ D
  step : ∀ n, F (ξ (n+1)) = ξ n

structure Branches (F : ℂ → ℂ) (D S Ω : Set ℂ) (g : ℂ → ℂ)
    (gₙ : ℕ → ℂ → ℂ) : Prop where
  start : gₙ 0 = g
  analytic : ∀ n, AnalyticOnNhd ℂ (gₙ n) Ω
  avoids : ∀ n, MapsTo (gₙ n) Ω S
  inside : ∀ n, MapsTo (gₙ (n+1)) Ω D
  step : ∀ n, ∀ z ∈ Ω, F (gₙ (n+1) z) = gₙ n z

end LeanLibrary.EscapePaths

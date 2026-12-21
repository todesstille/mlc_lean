module

public import LeanLibrary.ComplexDynamics.EscapePaths.JordanLog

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


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}

theorem closed_log_space (h : IsJordanDomain D) (h0 : (0:ℂ) ∈ D) :
    SimplyConnectedSpace (closedLog D) ∧ LocallyPathConnectedSpace (closedLog D) := by
  obtain ⟨l,hl,_⟩ := jordan_log h h0
  have hc : Convex ℝ closedHigh := convex_halfSpace_ge imLm.isLinear _
  let _ := hc.contractibleSpace (show closedHigh.Nonempty from ⟨0,by simp [closedHigh]⟩)
  let _ : LocallyPathConnectedSpace closedHigh := Convex.locallyPathConnectedSpace ℂ hc
  rw [← hl]
  exact ⟨(l.image closedHigh).toHomotopyEquiv.symm.simplyConnectedSpace,
    (l.image closedHigh).locallyPathConnectedSpace⟩

structure ClosedDeveloped (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (closedLog D)
  fiber : ∀ z ∈ closedLog D, g z ∈ Fiber F D (target z) k

theorem Sheet.closed_develop (s : Sheet F D) (d : DisksAt F D 1) (hd : IsJordanDomain D)
    (hu : target u ∉ D) (hv : v ∈ Fiber F D (target u) k) :
    ∃ g, ClosedDeveloped F D k g ∧ g u = v := by
  classical
  let S := closedLog D
  have ha : u ∈ S := hu
  obtain ⟨h₁,h₂⟩ := closed_log_space hd s.inside
  let p : C(S,ℂ) := ⟨fun z => target z,target_cont.comp continuous_subtype_val⟩
  have hm (z : S) : p z ∉ D := z.property
  have he : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hu⟩
  obtain ⟨G,⟨h0,hG⟩,_⟩ := s.monodromy d p hm ⟨u,ha⟩ ⟨v,hv.1,he.simple s⟩ hv.2
  let g (t : ℂ) := if ht : t ∈ S then (G ⟨t,ht⟩).val else 0
  have hg (t : ℂ) (ht : t ∈ S) : g t = (G ⟨t,ht⟩).val := dite_eq_left ht
  refine ⟨g,⟨?_,?_⟩,(hg u ha).trans (congrArg Subtype.val h0)⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show S.domRestrict g = Subtype.val ∘ G from funext fun t => hg t t.property]
    exact continuous_subtype_val.comp G.continuous
  · intro z hz
    rw [hg _ hz]
    exact ⟨(G ⟨z,hz⟩).property.1,congrFun hG ⟨z,hz⟩⟩

end LeanLibrary.EscapePaths

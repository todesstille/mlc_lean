module

public import LeanLibrary.ComplexDynamics.EscapePaths.ShortestLoop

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


theorem closed_log_filled (h : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (hj : IsJordanCurve K) (hm : K ⊆ closedLog D) : filledHull K ⊆ closedLog D := by
  let Ω := filledHull K \ K
  have hh := hj.isJordanDomain_filledHull_sdiff
  obtain ⟨z,hz⟩ := hh.nonempty
  obtain ⟨e,_,_,_,he⟩ := hj.exists_homeomorph_image_sphere_of_mem hz
  have hk : IsCompact (filledHull K) := he ▸ (isCompact_closedBall _ _).image e.continuous
  intro u hu hd
  have hn : u ∉ K := fun h' => hm h' hd
  have hv : D ⊆ target '' Ω := by
    refine h.subset_of_closure_inter_subset (target_open _ hh.isOpen)
      ⟨_,hd,mem_image_of_mem _ ⟨hu,hn⟩⟩ ?_
    rintro w ⟨hw,hd'⟩
    obtain ⟨v,hv,rfl⟩ := closure_minimal
      (image_mono (show Ω ⊆ filledHull K from sdiff_subset))
      (hk.image target_cont).isClosed hw
    exact ⟨v,⟨hv,fun hv' => hm hv' hd'⟩,rfl⟩
  obtain ⟨_,_,he'⟩ := hv h0
  exact Complex.exp_ne_zero _ he'

theorem Sheet.jordan_lift (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    (hc : Continuous q) (he : q 0 = q 1) (hm : ∀ t, target (q t) ∉ D)
    (hj : IsJordanCurve (range q)) {P : J → chart F D k} (hp : Continuous P)
    (hf : ∀ t, project F D k (P t) = target (q t)) : P 0 = P 1 := by
  let K := filledHull (range q)
  obtain ⟨z,hz⟩ := hj.isJordanDomain_filledHull_sdiff.nonempty
  obtain ⟨e,_,_,_,he'⟩ := hj.exists_homeomorph_image_sphere_of_mem hz
  have hK : SimplyConnectedSpace K ∧ LocallyPathConnectedSpace K := by
    let B := closedBall (0:ℂ) 1
    have hh := convex_closedBall (0:ℂ) (1:ℝ)
    let _ := hh.contractibleSpace (show B.Nonempty from ⟨0,mem_closedBall_self zero_le_one⟩)
    let _ : LocallyPathConnectedSpace B := Convex.locallyPathConnectedSpace ℂ hh
    unfold K
    rw [← he']
    exact ⟨(e.image B).toHomotopyEquiv.symm.simplyConnectedSpace,
      (e.image B).locallyPathConnectedSpace⟩
  obtain ⟨_,_⟩ := hK
  let f : C(K,ℂ) := ⟨fun z => target z,target_cont.comp continuous_subtype_val⟩
  have hh (t : K) : f t ∉ D :=
    closed_log_filled hd s.inside hj (range_subset_iff.mpr hm) t.property
  let Q : J → K := fun t => ⟨q t,subset_filledHull (mem_range_self t)⟩
  obtain ⟨G,⟨h0,hG⟩,_⟩ := s.monodromy d f hh (Q 0) (P 0) (hf 0)
  have heq : G ∘ Q = P := (T2Space.isSeparatedMap (project F D k)).eq_of_comp_eq
    (s.local_chart k).isLocallyInjective (G.continuous.comp (hc.subtype_mk _)) hp
    (funext fun t => (congrFun hG (Q t)).trans (hf t).symm) 0 h0
  rw [← heq,comp_apply,comp_apply,show Q 0 = Q 1 from Subtype.ext he]

end LeanLibrary.EscapePaths

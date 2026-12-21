module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopLift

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



local instance : ContractibleSpace J := (convex_Icc (0:ℝ) 1).contractibleSpace
  ⟨0,left_mem_Icc.mpr zero_le_one⟩

def RouteSet (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) :=
  {z : ℂ × ℂ | target z.1 ∉ D ∧ z.2 ∈ Fiber F D (target z.1) k}

theorem Sheet.route_eq (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    (h : JoinedIn (RouteSet F D k) (u,v) (u,w)) : v = w := by
  obtain ⟨p,hp⟩ := h
  have ha (t : J) : Exit F D k (p t).2 :=
    ⟨(hp t).2.1,by rw [(hp t).2.2]; exact (hp t).1⟩
  let Q (t : J) : ℂ × chart F D k := ((p t).1,⟨(p t).2,(ha t).before,(ha t).simple s⟩)
  have hc : Continuous Q := p.continuous.fst.prodMk (p.continuous.snd.subtype_mk _)
  have he := s.loop_lift d hd hc (by simp [Q]) (fun t => (hp t).1) (fun t => (hp t).2.2)
  simpa [Q] using congrArg (fun x => x.2.val) he

theorem in_route {ι : Type*} [TopologicalSpace ι] [PathConnectedSpace ι]
    {l P : ι → ℂ} (hl : Continuous l) (hp : Continuous P)
    (h : ∀ t, target (l t) ∉ D) (he : ∀ t, P t ∈ Fiber F D (target (l t)) k)
    (a b : ι) : JoinedIn (RouteSet F D k) (l a,P a) (l b,P b) := by
  let f (t : ι) := (l t,P t)
  exact ((isPathConnected_range (hl.prodMk hp)).joinedIn _
    (mem_range_self a) _ (mem_range_self b)).mono
    (show range f ⊆ RouteSet F D k from range_subset_iff.mpr fun t => ⟨h t,he t⟩)

theorem Sheet.route (s : Sheet F D) (d : DisksAt F D 1)
    (hc : Continuous q) (hm : ∀ t, target (q t) ∉ D)
    (hv : v ∈ Fiber F D (target (q 0)) k) :
    ∃ f : J → ℂ, Continuous f ∧ f 0 = v ∧ ∀ t, f t ∈ Fiber F D (target (q t)) k := by
  have he : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hm 0⟩
  obtain ⟨P,h0,hP⟩ := s.path d ⟨target ∘ q,target_cont.comp hc⟩ hm
    ⟨v,hv.1,he.simple s⟩ hv.2
  exact ⟨_,continuous_subtype_val.comp P.continuous,congrArg Subtype.val h0,
    fun t => ⟨(P t).property.1,congrFun hP t⟩⟩

theorem Sheet.climb (s : Sheet F D) (d : DisksAt F D 1)
    (hc : Continuous q) (hm : ∀ t, target (q t) ∉ D)
    (hv : v ∈ Fiber F D (target (q 1)) k) :
    ∃ u, u ∈ Fiber F D (target (q 0)) k ∧ JoinedIn (RouteSet F D k) (q 1,v) (q 0,u) := by
  let l := q ∘ unitInterval.symm
  have hl : Continuous l := hc.comp (by fun_prop)
  have hh (t : J) : target (l t) ∉ D := hm _
  obtain ⟨f,hf,h0,ht⟩ := s.route d hl hh (v := v) (by simpa [l] using hv)
  exact ⟨f 1,by simpa [l] using ht 1,by simpa [l,h0] using in_route hl hf hh ht 0 1⟩

end LeanLibrary.EscapePaths

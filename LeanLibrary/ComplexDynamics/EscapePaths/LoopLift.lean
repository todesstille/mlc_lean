module

public import LeanLibrary.ComplexDynamics.EscapePaths.JordanInside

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


/-- In the logarithmic exterior every lift of a loop closes, even at
a non-locally-connected boundary. If the endpoints differed, simplify
the path in the graph of the projection. Its projection is locally
injective, so its shortest return bounds a Jordan disk in the exterior.
On that disk ordinary monodromy makes the return close upstairs. -/
theorem Sheet.loop_lift (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    {p : J → ℂ × chart F D k} (hc : Continuous p) (he : (p 0).1 = (p 1).1)
    (hm : ∀ t, target (p t).1 ∉ D)
    (hf : ∀ t, project F D k (p t).2 = target (p t).1) : p 0 = p 1 := by
  by_contra hn
  obtain ⟨l,hl,hi,h0,h1,hr⟩ := simple_arc hc hn
  let Q (t : J) := (l t).1
  let P (t : J) := (l t).2
  have hh (t : J) : target (Q t) ∉ D ∧ project F D k (P t) = target (Q t) := by
    obtain ⟨u,hu⟩ := hr (mem_range_self t)
    unfold Q P
    rw [← hu]
    exact ⟨hm u,hf u⟩
  have hj : IsLocallyInjective Q := by
    intro t
    obtain ⟨U,hu,hx,hu'⟩ := (s.local_chart k).isLocallyInjective (P t)
    refine ⟨P ⁻¹' U,hu.preimage hl.snd,hx,?_⟩
    intro x hx y hy he'
    apply hi
    exact Prod.ext he' (hu' hx hy (((hh x).2.trans (congrArg target he')).trans (hh y).2.symm))
  obtain ⟨x,y,hxy,hq,hJ⟩ := shortest_loop (q := Q) hl.fst hj (by unfold Q; rw [h0,h1,he])
  have he' : P x = P y := by
    have hu := Icc.continuous_convexComb x y
    have h := s.jordan_lift d hd (q := Q ∘ Icc.convexComb x y) (hl.fst.comp hu)
      (by simpa using hq) (fun u => (hh _).1) hJ (P := P ∘ Icc.convexComb x y)
      (hl.snd.comp hu) (fun t => (hh _).2)
    simpa using h
  exact hxy.ne (hi (Prod.ext hq he'))

/-- Two points in any path-connected piece of the graph with the
same first coordinate coincide. -/
theorem Sheet.no_twist (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    {U : Set (ℂ × chart F D k)} (hp : IsPathConnected U)
    (hf : ∀ t ∈ U, target t.1 ∉ D ∧ project F D k t.2 = target t.1) :
    InjOn Prod.fst U := by
  intro x hx y hy he
  obtain ⟨p,hp'⟩ := hp.joinedIn _ hx _ hy
  simpa using s.loop_lift d hd p.continuous (by simpa using he)
    (fun t => (hf _ (hp' t)).1) (fun t => (hf _ (hp' t)).2)

end LeanLibrary.EscapePaths

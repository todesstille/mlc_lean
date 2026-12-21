module

public import LeanLibrary.ComplexDynamics.EscapePaths.CutAgreement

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

structure RegularPath (F : ℂ → ℂ) (D : Set ℂ) (f q : J → ℂ) : Prop where
  cont : Continuous f
  inside : ∀ t, f t ∈ D
  value : ∀ t, F (f t) = q t
  regular : ∀ t, q t ∈ regular_values

def EndCharts (F : ℂ → ℂ) (D : Set ℂ) :=
  ∀ {Y}, Inverse F D Y → ∃ X c r, c ∉ D ∧ RightInverse F D Y X c r

/-- §4.3. All sufficiently large numbers of turns land in one and the
same end chart. The loop may touch the boundary of the dynamical domain.
Only the compact cut joining 0 and 1 is forbidden. -/
theorem Cut.preimage (d : Cut K) (s : Sheet F D) (p : Loop K b) (h : EndCharts F D)
    (hv : v ∈ D) (he : F v = target (b 0)) :
    ∃ Y X c r, Inverse F D Y ∧ c ∉ D ∧ RightInverse F D Y X c r ∧
      ∀ᶠ n : ℕ in atTop, ∃ f, RegularPath F D f (repeatTarget b n) ∧ f 0 = v ∧
        f 1 = X (b 0+n) := by
  obtain ⟨q,hq,hu,h1,hn,hs⟩ := p.ascent d.path d.zero 1
  obtain ⟨g,hg,h0⟩ := s.cut_lift d (p.outside 0) hv he
  have hb : b 0 ∈ outer K (b 0) := mem_connectedComponentIn (p.outside 0)
  have hc := outer_reach hq hn (t := 1) (u := b 0) (by rwa [h1]) 0
  have hd : OverCut F D K (q 0) g := by
    have hh : outer K (q 0) = outer K (b 0) := (connectedComponentIn_eq hc).symm
    exact ⟨hh.symm ▸ hg.cont,hh.symm ▸ hg.inside,fun z hz => hg.right z (hh ▸ hz)⟩
  have hh : q 0 ∈ EscapePaths.high 0 := zero_lt_one.trans_le hu
  obtain ⟨Y,hi,hy⟩ := s.inverse hh (hg.inside hc) (hg.right _ hc)
  obtain ⟨X,c,r,hc',hx⟩ := h hi
  refine ⟨Y,X,c,r,hi,hc',hx,?_⟩
  filter_upwards [hd.returning s d hi hx hq hh hs hn hy.symm] with n he'
  have hw := wind_cont p.cont p.shift n
  have hm := outer_reach hw (p.strict n) (u := b 0) (t := 0) (by rwa [wind_zero])
  refine ⟨g ∘ wind b n,⟨hg.cont.comp_continuous hw hm,fun t => hg.inside (hm t),
    fun t => hg.right _ (hm t),fun t => d.regular (p.strict n t)⟩,by simpa using h0,?_⟩
  simpa [h1] using he'

theorem first_ends : EndCharts lower lowerDomain := by
  intro Y hi
  obtain ⟨c,hc,hl⟩ := first_lands hi
  obtain ⟨X,r,hx⟩ := first_extension hi hl
  exact ⟨X,c,r,hc,hx⟩

end LeanLibrary.EscapePaths

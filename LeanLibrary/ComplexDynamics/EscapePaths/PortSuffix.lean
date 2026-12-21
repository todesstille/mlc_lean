module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortClock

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

/-- The current value of a lifted clock, before the final suffix of its
parent history. The same suffix is valid at the limiting value. -/
structure EndSuffix (F : ℂ → ℂ) (D : Set ℂ) (U Z A : ℂ → ℂ) (s : ℂ)
    (r : ℝ) (z v : ℂ) (n : ℕ) : Prop extends EndClock F U Z s r z where
  hol : AnalyticOnNhd ℂ A (high r)
  off : MapsTo A (high r) (post F)ᶜ
  unramified : ∀ t ∈ high r, deriv A t ≠ 0
  limit : Tendsto A atHeight (𝓝 v)
  avoids : v ∈ (post F)ᶜ
  suffix : ∀ t ∈ high r, History F D (A t) (U (Z t)) n
  last : History F D v (U z) n

theorem simply_high (r : ℝ) : IsSimplyConnected (high r) := by
  let _ := (high_convex r).contractibleSpace (inhabited_high r)
  exact inferInstanceAs (SimplyConnectedSpace (high r))

theorem Port.suffix_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (hd : Pullable F D)
    (hm : MapsTo g (high 0) (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ high 0, X (g t) = 1 + turn t) :
    ∃ r Z A z v n, EndSuffix F D U Z A s r z v n ∧ ∃ u ∈ high r, ∃ w ∈ outlet L,
      g u = target (s*w+c) ∧ ∃ k, History F D (Y w) (A u) k := by
  obtain ⟨r,Z,z,hz,u,hu,w,hw,hi,k,hk⟩ := h.clock hm he
  obtain ⟨η,hη,hη₀,hη'⟩ := (h.charts.backward hw).with_history (by simp) hk
  obtain ⟨T,ht,hT⟩ := hη.branches h.charts.cover (high_open r) (simply_high r) hu off_post
    (fun _ _ hp ha => hp (post_forward h.charts.fixed ha)) hz.analytic hz.free hη₀.symm
  have hh := (h.charts.incoming _ hz.final).continuousAt.tendsto.comp hz.tend
  obtain ⟨n,v,_,hv,hv',hH⟩ := ht.free_end_planar hs hd h.charts.distinct hh
    (h.charts.right hz.final) (h.charts.omits _ hz.final)
  refine ⟨r,Z,T n,z,v,n,⟨hz,ht.analytic n,ht.avoids n,?_,hv',hv,
    fun _ hx => ht.history hx n,hH⟩,u,hu,w-n,outlet_sub hw _,by rw [signed_minus h.sign,hi],
    k,?_⟩
  · intro t ht'
    obtain ⟨V,hV,hI⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
      (hz.analytic t ht')).mpr (hz.regular t ht')
    apply (exists_injOn_nhds_iff_deriv_ne_zero (ht.analytic n t ht')).mp
    refine ⟨_,inter_mem hV ((high_open r).mem_nhds ht'),?_⟩
    intro x hx y hy he'
    apply hI hx.1 hy.1
    rw [← ht.iterate hx.2 n,← ht.iterate hy.2 n,he']
  have hh' := ht.between hu n k
  rwa [add_comm n k,hT,hη'] at hh'

theorem Port.suffix (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (hd : DisksAt F D 1)
    (hm : MapsTo g (high 0) (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ high 0, X (g t) = 1 + turn t) :
    ∃ r Z A z v n, EndSuffix F D U Z A s r z v n ∧ ∃ u ∈ high r, ∃ w ∈ outlet L,
      g u = target (s*w+c) ∧ ∃ k, History F D (Y w) (A u) k :=
  Port.suffix_planar h hs.planar (hs.pullable hd) hm he

end LeanLibrary.EscapePaths

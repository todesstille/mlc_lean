module

public import LeanLibrary.ComplexDynamics.EscapePaths.Reference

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

/-- Every fixed depth has an analytic lift. The neighborhood can
depend on the depth. The external property is read step by step. -/
theorem Branches.motion (h : Branches F D Kᶜ Ω target gₙ) (s : Sheet F D) (d : Cut K)
    (hg : RootFamily a F D G) (hr : Reads F D G E)
    (hb : Continuous b) (hm : ∀ t, b t ∈ Ω)
    (hc : NearPath a (target ∘ b) C) (he : ∀ᶠ p in nearby a, ∀ t, C p.1 t p.2 ∈ E p.1 p.2)
    (n : ℕ) :
    ∃ H, NearPath a (gₙ n ∘ b) H ∧
      ∀ᶠ p in nearby a, ∀ t, H p.1 t p.2 ≠ 0 ∧ H p.1 t p.2 ∈ E p.1 p.2 ∧
        (frozen G p.1 p.2)^[n] (H p.1 t p.2) = C p.1 t p.2 := by
  induction n with
  | zero =>
    rw [h.start]
    refine ⟨C,hc,?_⟩
    have hh := hc.transfer (P := fun p => p.2.2 ≠ 0)
      (fun t => (continuous_snd.continuousAt.tendsto.comp tendsto_snd).eventually
        (eventually_ne_nhds (show (target ∘ b) t ≠ 0 from Complex.exp_ne_zero _)))
    filter_upwards [hh,he] with p ha h₀ t using ⟨ha t,h₀ t,rfl⟩
  | succ n ih =>
    obtain ⟨H,hH,ho⟩ := ih
    have hf : RegularPath F D (gₙ (n+1) ∘ b) (gₙ n ∘ b) :=
      ⟨(h.analytic _).continuousOn.comp_continuous hb hm,fun t => h.inside n (hm t),
        fun t => h.step n _ (hm t),fun t => d.complement (h.avoids n (hm t))⟩
    obtain ⟨L,hL⟩ := hf.lift s hg hH
    have hl := hL.out hf s hr (ho.mono fun _ hh t => (hh t).2.1)
    refine ⟨L,hL.path,?_⟩
    filter_upwards [hl,hL.value,ho] with p hp hv he' t
    refine ⟨(hp t).1,(hp t).2,?_⟩
    rw [iterate_succ_apply,show frozen G p.1 p.2 (L p.1 t p.2) = H p.1 t p.2 from hv t]
    exact (he' t).2.2

theorem Branches.more (h : Branches F D S Ω g gₙ) (hu : u ∈ Ω)
    (hv : History F D (g u) p l) (n : ℕ) : History F D (gₙ n u) p (l+n) := by
  induction n with
  | zero => rw [h.start]; exact hv
  | succ n ih =>
    rw [Nat.add_succ l n]
    refine ⟨?_,by rw [iterate_succ_apply,h.step n u hu]; exact ih.value⟩
    intro i hi
    cases i with
    | zero => exact h.inside n hu
    | succ i =>
      rw [iterate_succ_apply,h.step n u hu]
      exact ih.inside i (by omega)

theorem RealHistory.more (h : RealHistory a G v l x y) {z : ℕ → ℂ → ℂ}
    (hl : Tendsto (uncurry z) (nearby a) (𝓝 u))
    (he : ∀ᶠ p in nearby a, (frozen G p.1 p.2)^[n] (z p.1 p.2) = x p.1 p.2) :
    RealHistory a G u (l+n) z y := by
  refine ⟨hl,?_⟩
  filter_upwards [h.hit,he] with p hh hp
  rw [iterate_add_apply,hp]; exact hh

end LeanLibrary.EscapePaths

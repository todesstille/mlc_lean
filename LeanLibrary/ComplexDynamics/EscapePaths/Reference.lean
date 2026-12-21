module

public import LeanLibrary.ComplexDynamics.EscapePaths.WindClass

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

/-- The comparison paths can be taken in a repelling petal. No
escape property for them or their perturbations is assumed. -/
structure Reference (F : ℂ → ℂ) (D K : Set ℂ) (Z : ℕ → J → ℂ) : Prop where
  cont : ∀ n, Continuous (Z n)
  avoids : ∀ t, Z 0 t ∉ K
  inside : ∀ n t, Z (n+1) t ∈ D
  step : ∀ n t, F (Z (n+1) t) = Z n t
  shift : ∀ n, F (Z n 0) = Z n 1
  limit : Tendsto (fun n => Z n 0) atTop (𝓝 0)

theorem Reference.log (h : Reference F D K Z) (d : Cut K) :
    ∃ b, Continuous b ∧ target ∘ b = Z 0 := by
  have hn (t) := (d.complement (h.avoids t)).1
  obtain ⟨L,R,hl⟩ := local_log (hn 0)
  have he : turn (-L (Z 0 0)) = Z 0 0 := hl.right _ (mem_closedBall_self hl.pos.le)
  obtain ⟨f,hf,_,he'⟩ := phase_path (h.cont 0) hn he
  exact ⟨fun t => -f t,hf.neg,funext fun t => by simp [target,he']⟩

theorem Cut.log_path (d : Cut K) (hb : Continuous b) (h0 : b 0 = u)
    (hm : ∀ t, target (b t) ∉ K) : ∀ t, b t ∈ outer K u := by
  subst u
  have hn (t) : target (b t) ∉ closure K := by rw [d.closed.closure_eq]; exact hm t
  exact outer_reach hb hn (t := 0) (mem_connectedComponentIn (hn 0))

theorem Reference.matching (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hb : Continuous b) (he : target ∘ b = Z 0)
    (hg : Branches F D Kᶜ (outer K (b 0)) target gₙ)
    (ha : ∀ n, gₙ n (b 0) = Z n 0) :
    ∀ n, gₙ n ∘ b = Z n := by
  have hm := d.log_path hb rfl (fun t => by rw [show target (b t) = Z 0 t from congrFun he t]; exact h.avoids t)
  intro n
  induction n with
  | zero => rw [hg.start,he]
  | succ n ih =>
    refine s.agree_on_path ((hg.analytic _).continuousOn.comp_continuous hb hm) (h.cont _)
      (fun t => hg.inside n (hm t)) (h.inside n)
      (fun t => d.complement (hg.avoids n (hm t))) (fun t => hg.step n _ (hm t))
      (fun t => (h.step _ _).trans (congrFun ih t).symm) (t₀ := 0) (ha _)

theorem Reference.tower (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (hb : Continuous b) (he : target ∘ b = Z 0) :
    ∃ gₙ, Branches F D Kᶜ (outer K (b 0)) target gₙ ∧ ∀ n, gₙ n ∘ b = Z n := by
  have hh : Backward F D (fun n => Z n 0) := ⟨fun n => h.inside n 0,fun n => h.step n 0⟩
  have hu : target (b 0) = Z 0 0 := congrFun he 0
  obtain ⟨gₙ,hg,ha,_⟩ := hh.log_tower s.regular_cover d hs.back
    (by rw [hu]; exact h.avoids 0) hu
  exact ⟨gₙ,hg,h.matching s d hb he hg ha⟩

end LeanLibrary.EscapePaths

module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalLift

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


/-- Local holomorphic motions on the phase plane are uniform on each
fixed compact, including for the external test. -/
theorem motion_of_near (h : ∀ a, NearPath a q W)
    (he : ∀ a : ℂ, ∀ᶠ p in nearby a, ∀ t, W p.1 t p.2 ∈ E p.1 p.2) :
    TargetMotion E q W := by
  refine ⟨(h 0).cont,?_,?_,?_,?_⟩
  · intro K hk
    filter_upwards [on_compact hk (fun a _ => (h a).hol)] with n hn t z hz using hn _ hz t
  · intro K hk
    filter_upwards [on_compact hk (fun a _ => (h a).joint_at)] with n hn z hz using
      (hn _ hz.2 z.1).continuousWithinAt
  · intro K hk
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [on_compact hk (fun a _ => (h a).limit _ (half_pos hε))] with n hn z hz
    rw [dist_comm,dist_eq_norm]
    exact (hn _ hz.2 z.1).trans_lt (half_lt_self hε)
  · intro K hk
    filter_upwards [on_compact hk (fun a _ => he a)] with n hn t z hz using hn _ hz t

theorem NearPath.change (h : NearPath a q W)
    (he : ∀ᶠ p in nearby a, ∀ t, W p.1 t p.2 = C p.1 t p.2) : NearPath a q C := by
  obtain ⟨ρ,hρ,hR⟩ := near_disk (he.and (h.hol.and h.joint_at))
  have hu : ∀ᶠ p in nearby a, p.2 ∈ ball a ρ :=
    tendsto_snd.eventually (ball_mem_nhds _ hρ)
  refine ⟨h.cont,?_,⟨ρ,hρ,?_⟩,?_⟩
  · filter_upwards [tendsto_fst.eventually hR,hu] with p hp hv t
    refine ((hp _ hv).2.1 t).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hv] with z hz using (hp z hz).1 t
  · filter_upwards [hR] with n hn
    apply ContinuousOn.congr (f := uncurry (W n))
    · exact fun z hz => ((hn z.2 hz.2).2.2 z.1).continuousWithinAt
    · exact fun z hz => ((hn z.2 hz.2).1 z.1).symm
  · intro ε hε
    filter_upwards [he,h.limit _ hε] with p he' hp t
    rw [← he' t]
    exact hp t

/-- Precompose the parent's motion with a holomorphic phase which
goes to zero (or to another specified integral phase). -/
theorem NearPath.substitute (h : NearPath a q W) {z : ℂ}
    (hb : Tendsto (uncurry B) (nearby z) (𝓝 a))
    (ha : ∀ᶠ p in nearby z, AnalyticAt ℂ (B p.1) p.2) :
    NearPath z q (fun n t => W n t ∘ B n) := by
  have ht := (show Tendsto (fun p : ℕ × ℂ => p.1) (nearby z) atTop from tendsto_fst).prodMk hb
  obtain ⟨ρ,hρ,hr⟩ := near_disk (ha.and (ht.eventually h.joint_at))
  refine ⟨h.cont,?_,⟨ρ,hρ,?_⟩,fun ε he => ht.eventually (h.limit ε he)⟩
  · filter_upwards [ha,ht.eventually h.hol] with p hp h' t using (h' t).comp (f := B p.1) hp
  filter_upwards [hr] with n hn
  intro u hu
  exact ((hn u.2 hu.2).2 u.1).comp
    (f := fun x : J × ℂ => (x.1,B n x.2))
    (continuousAt_fst.prodMk ((hn _ hu.2).1.continuousAt.comp continuousAt_snd)) |>.continuousWithinAt

end LeanLibrary.EscapePaths

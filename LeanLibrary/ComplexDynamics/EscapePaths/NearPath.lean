module

public import LeanLibrary.ComplexDynamics.EscapePaths.PullJoint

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

/-- Local holomorphic motion near a root, continuous jointly in the
path variable and the parameter. No global domain in phase is imposed. -/
structure NearPath (a : ℂ) (q : J → ℂ) (W : ℕ → J → ℂ → ℂ) : Prop where
  cont : Continuous q
  hol : ∀ᶠ p in nearby a, ∀ t, AnalyticAt ℂ (W p.1 t) p.2
  joint : ∃ ρ > 0, ∀ᶠ n in atTop, ContinuousOn (uncurry (W n)) (univ ×ˢ ball a ρ)
  limit : ∀ ε > 0, ∀ᶠ p in nearby a, ∀ t, ‖W p.1 t p.2 - q t‖ ≤ ε

theorem TargetMotion.near (h : TargetMotion E q W) (a : ℂ) : NearPath a q W := by
  have hc := isCompact_closedBall a 1
  have hb := closedBall_mem_nhds a one_pos
  refine ⟨h.cont,?_,⟨1,one_pos,?_⟩,?_⟩
  · exact eventually_prod_iff.mpr ⟨_,h.hol _ hc,_,hb,fun {_} hn {_} hz t => hn t _ hz⟩
  · exact (h.joint _ hc).mono fun _ hn => hn.mono (prod_mono_right ball_subset_closedBall)
  · intro ε hε
    have hh := Metric.tendstoUniformlyOn_iff.mp (h.limit _ hc) ε hε
    refine eventually_prod_iff.mpr ⟨_,hh,_,hb,?_⟩
    intro n hn z hz t
    rw [← dist_eq_norm,dist_comm]
    exact (hn (t,z) ⟨mem_univ _,hz⟩).le

theorem TargetMotion.external (h : TargetMotion E q W) (a : ℂ) :
    ∀ᶠ p in nearby a, ∀ t, W p.1 t p.2 ∈ E p.1 p.2 :=
  eventually_prod_iff.mpr ⟨_,h.out _ (isCompact_closedBall a 1),_,
    closedBall_mem_nhds a one_pos,fun {_} hn {_} hz t => hn t _ hz⟩

theorem NearPath.point (h : NearPath a q W) (t : J) :
    Tendsto (fun p : ℕ × ℂ => W p.1 t p.2) (nearby a) (𝓝 (q t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.limit _ (half_pos hε)] with p hp
  rw [dist_eq_norm]
  exact (hp t).trans_lt (half_lt_self hε)

theorem NearPath.outgoing (h : NearPath a (U ∘ b) W)
    (hb : Continuous b) (he : b 1 = b 0 + 1) : Outgoing a U b W :=
  ⟨hb,he,h.hol,h.joint,h.limit⟩

theorem NearPath.joint_at (h : NearPath a q W) :
    ∀ᶠ p in nearby a, ∀ t, ContinuousAt (uncurry (W p.1)) (t,p.2) := by
  obtain ⟨ρ,hρ,hh⟩ := h.joint
  refine eventually_prod_iff.mpr ⟨_,hh,_,ball_mem_nhds a hρ,?_⟩
  intro n hn z hz t
  exact hn.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hz⟩)

theorem near_disk {P : ℕ × ℂ → Prop} (hp : ∀ᶠ p in nearby a, P p) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ ball a ρ, P (n,z) := by
  obtain ⟨_,ha,_,hb,hh⟩ := eventually_prod_iff.mp hp
  obtain ⟨ρ,hρ,he⟩ := Metric.mem_nhds_iff.mp hb
  exact ⟨ρ,hρ,ha.mono fun _ hn _ hz => hh hn (he hz)⟩

end LeanLibrary.EscapePaths

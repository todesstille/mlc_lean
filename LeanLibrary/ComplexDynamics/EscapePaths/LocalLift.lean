module

public import LeanLibrary.ComplexDynamics.EscapePaths.NearPull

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

theorem NearPath.along (h : NearPath a q W) (t : J) :
    Tendsto (fun p : (ℕ × ℂ) × J => W p.1.1 p.2 p.1.2) ((nearby a) ×ˢ 𝓝 t) (𝓝 (q t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := (h.cont.continuousAt (x := t)).eventually (ball_mem_nhds _ (half_pos hε))
  filter_upwards [tendsto_fst.eventually (h.limit _ (half_pos hε)),
    tendsto_snd.eventually hu] with p ha hb
  have hh := ha p.2
  rw [← dist_eq_norm] at hh
  refine (dist_triangle _ (q p.2) _).trans_lt ?_
  linarith [show dist (q p.2) (q t) < ε/2 from hb]

theorem NearPath.transfer (h : NearPath a q W) {P : ℕ × ℂ × ℂ → Prop}
    (hp : ∀ t, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,q t), P p) :
    ∀ᶠ p in nearby a, ∀ t, P (p.1,p.2,W p.1 t p.2) := by
  let Q := fun p : (ℕ × ℂ) × J => P (p.1.1,p.1.2,W p.1.1 p.2 p.1.2)
  have he (t : J) : ∀ᶠ p in (nearby a) ×ˢ 𝓝 t, Q p := by
    have H := (show Tendsto (fun p : (ℕ × ℂ) × J => p.1.1)
      ((nearby a) ×ˢ 𝓝 t) atTop from tendsto_fst.comp tendsto_fst).prodMk
      ((tendsto_snd.comp tendsto_fst).prodMk_nhds (h.along t))
    exact H.eventually (hp t)
  have hh : ∀ᶠ p in (nearby a) ×ˢ 𝓝ˢ (univ : Set J), Q p :=
    isCompact_univ.mem_prod_nhdsSet_of_forall (fun t _ => he t)
  obtain ⟨_,ha,_,hb,he'⟩ := eventually_prod_iff.mp hh
  filter_upwards [ha] with p hn t using he' hn (subset_of_mem_nhdsSet hb (mem_univ t))

theorem RegularPath.regular_at (h : RegularPath F D f q) (t : J) :
    F (f t) ∈ regular_values := by rw [h.value]; exact h.regular t

theorem RegularPath.nonzero (h : RegularPath F D f q) (s : Sheet F D) (t : J) :
    f t ≠ 0 := fun he => (h.regular_at t).1 (by rw [he,s.fixed])

theorem Sheet.derivative (s : Sheet F D) (hu : u ∈ D) (hr : F u ∈ regular_values) :
    deriv F u ≠ 0 := by
  have hh : D.indicator F u ∈ regular_values := by rw [indicator_of_mem hu]; exact hr
  obtain ⟨e,he,hf⟩ := s.cover.isLocalHomeomorphOn _ hh
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (s.hol _ hu)).mp
  refine ⟨e.source ∩ D,inter_mem (e.open_source.mem_nhds he) (s.op.mem_nhds hu),?_⟩
  intro x hx y hy heq
  apply e.injOn hx.1 hy.1
  rw [← hf,indicator_of_mem hx.2,indicator_of_mem hy.2,heq]

structure LocalLift (a : ℂ) (G : ℕ → ℂ × ℂ → ℂ) (f : J → ℂ)
    (C W : ℕ → J → ℂ → ℂ) : Prop where
  path : NearPath a f C
  value : ∀ᶠ p in nearby a, ∀ t, G p.1 (p.2,C p.1 t p.2) = W p.1 t p.2
  only : ∃ ε > 0, ∀ᶠ p in nearby a, ∀ t, ∀ v ∈ closedBall (f t) ε,
    G p.1 (p.2,v) = W p.1 t p.2 → v = C p.1 t p.2

theorem RegularPath.lift (h : RegularPath F D f q) (s : Sheet F D)
    (hg : RootFamily a F D G) (ht : NearPath a q W) :
    ∃ C, LocalLift a G f C W := by
  obtain ⟨r,δ,_,hw⟩ := windows s.op s.hol (isCompact_range h.cont)
    (range_subset_iff.mpr h.inside)
    (by rintro _ ⟨t,rfl⟩; exact s.derivative (h.inside t) (h.regular_at t)) zero_lt_one
  have hq : F ∘ f = q := funext h.value
  obtain ⟨C,hc,he⟩ := hg.pull hw h.cont (hq.symm ▸ ht)
  exact ⟨C,hc,he.mono fun _ hh t => (hh t).1,
    2*r,by linarith [hw.pos],he.mono fun _ hh t => (hh t).2⟩

end LeanLibrary.EscapePaths

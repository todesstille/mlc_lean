module

public import LeanLibrary.ComplexDynamics.EscapePaths.EveryPhase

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


/-- Local lifts can all be made with the same functions, on compact
phase sets that need not be specified at the time of the choice. -/
theorem common_lift (hg : ∀ a, RootFamily a U V G)
    (hu : IsOpen V) (hc : AnalyticOnNhd ℂ U V) (hb : Continuous b)
    (hm : ∀ t, b t ∈ V) (hd : ∀ t, deriv U (b t) ≠ 0)
    (ht : ∀ a, NearPath a (U ∘ b) W) :
    ∃ C, ∀ a, LocalLift a G b C W := by
  obtain ⟨r,δ,_,hw⟩ := windows hu hc (isCompact_range hb) (range_subset_iff.mpr hm)
    (by rintro _ ⟨t,rfl⟩; exact hd t) zero_lt_one
  let sol (n : ℕ) (t : J) (z v : ℂ) := v ∈ closedBall (b t) (2*r) ∧ G n (z,v) = W n t z
  choose! C hC using fun n t z (h : ∃ v, sol n t z v) => h
  refine ⟨C,?_⟩
  intro a
  obtain ⟨P,hP,hval⟩ := (hg a).pull hw hb (ht a)
  have he : ∀ᶠ p in nearby a, ∀ t, P p.1 t p.2 = C p.1 t p.2 := by
    filter_upwards [hval,hP.limit _ hw.pos] with p hp hv t
    have hu' : sol p.1 t p.2 (P p.1 t p.2) :=
      ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hv t,hw.pos]),(hp t).1⟩
    have hh := hC p.1 t p.2 ⟨_,hu'⟩
    exact ((hp t).2 _ hh.1 hh.2).symm
  refine ⟨hP.change he,?_,_,show 0 < 2*r by linarith [hw.pos],?_⟩
  · filter_upwards [he,hval] with p h₁ h₂ t
    rw [← h₁]; exact (h₂ t).1
  filter_upwards [he,hval] with p h₁ h₂ t v hv hf
  exact ((h₂ t).2 v hv hf).trans (h₁ t)

theorem LocalLift.step (h : LocalLift a G b C W) (hb : b 1 = b 0 + 1)
    (he : ∀ᶠ p in nearby a, G p.1 (p.2,C p.1 0 p.2 + 1) = W p.1 1 p.2) :
    ∀ᶠ p in nearby a, C p.1 1 p.2 = C p.1 0 p.2 + 1 := by
  obtain ⟨ε,hε,hu⟩ := h.only
  filter_upwards [hu,he,(h.path.point 0).eventually (closedBall_mem_nhds _ hε)] with p hp hv ht
  exact (hp 1 _ (by rwa [mem_closedBall,hb,dist_add_right]) hv).symm

end LeanLibrary.EscapePaths

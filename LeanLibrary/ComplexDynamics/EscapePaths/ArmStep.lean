module

public import LeanLibrary.ComplexDynamics.EscapePaths.RootEquation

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

def sample (a : ℂ) (k : ℕ) (f : J → ℂ) := tune a k ∘ f

theorem Route.mem (h : Route P b r f) (t : J) : f t ∈ disks b r :=
  mem_iUnion.mpr ⟨t,mem_closedBall.mpr (by linarith [h.near t,h.pos])⟩

theorem Route.sample_cont (h : Route P b r f)
    (ht : AnalyticOnNhd ℂ (tune a k) (disks b r)) :
    Continuous (sample a k f) := ht.continuousOn.comp_continuous h.cont h.mem

theorem Route.read (h : Route (rootEquation G C a n k) b r f) (t : J) :
    moved G k n (sample a k f t) = C n t (sample a k f t) :=
  sub_eq_zero.mp (h.root t)

/-- Abel compatibility of the end targets identifies the two phase
parameters exactly. No limiting statement in k is used here. -/
theorem Route.next {g : J → ℂ} (h : Route (rootEquation G C a n k) b r f)
    (h' : Route (rootEquation G C a n (k+1)) b r g)
    (hs : b 1 = b 0 + 1)
    (he : ∀ z ∈ disks b r,
      C n 1 (tune a k z) = G n (tune a k z,C n 0 (tune a k z))) :
    sample a k f 0 = sample a (k+1) g 1 := by
  have hh : f 0+1 ∈ closedBall (b 1) (2*r) := by
    rw [mem_closedBall,hs,dist_add_right]
    linarith [h.near 0,h.pos]
  have hw : moved G k n (tune a k (f 0)) = C n 0 (tune a k (f 0)) := h.read 0
  have hx : f 0+1 = g 1 := by
    apply h'.only _ _ hh
    simp only [rootEquation,passage,adjusted,tune_step,moved,hw,he _ (h.mem 0),sub_self]
  rw [sample,sample,comp_apply,comp_apply,← hx,tune_step]

/-- Joint thresholds for the root equation and the exact neighbour
identity. Both are uniform in the infinite tail k ≥ N. -/
theorem PassageLimit.tail (h : PassageLimit a U V G) (ho : Outgoing a U b C)
    (hw : Window U V (range b) r δ)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a, C p.1 1 p.2 = G p.1 (p.2,C p.1 0 p.2)) :
    ∀ᶠ p : ℕ × ℕ in atTop, ∃ f, Route (rootEquation G C a p.1 p.2) b r f ∧
      Continuous (sample a p.2 f) ∧ (∀ t, ‖sample a p.2 f t‖ ≤ ‖a‖+1) ∧
      ∀ g, Route (rootEquation G C a p.1 (p.2+1)) b r g →
        sample a p.2 f 0 = sample a (p.2+1) g 1 := by
  have hc := disks_compact ho.cont r
  filter_upwards [h.solve ho hw,tune_control a hc,tune_event he hc] with p hp ht hm
  obtain ⟨f,hf⟩ := hp
  exact ⟨f,hf,hf.sample_cont ht.1,fun t => ht.2 _ (hf.mem t),fun _ hg => hf.next hg ho.shift hm⟩

end LeanLibrary.EscapePaths

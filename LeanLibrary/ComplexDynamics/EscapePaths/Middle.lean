module

public import LeanLibrary.ComplexDynamics.EscapePaths.Departure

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

variable {H : ℕ → J → ℂ → ℂ}

/-- All targets of an ordinary compact path escape on its parameter disks. -/
structure Outside (E : ℕ → ℂ → Set ℂ) (b q : J → ℂ) (r : ℝ)
    (C : ℕ → J → ℂ → ℂ) : Prop extends Deforms b q r C where
  out : ∀ᶠ n in atTop, ∀ t, ∀ z ∈ closedBall (b t) r, C n t z ∈ E n z

/-- Only smallness is assumed on the middle path. Its targets need
not converge, and neither its subdivision nor its length is bounded. -/
structure Middle (E : ℕ → ℂ → Set ℂ) (a c : ℂ) (r δ : ℝ)
    (H : ℕ → J → ℂ → ℂ) : Prop where
  hol : ∀ᶠ n in atTop, ∀ t, AnalyticOnNhd ℂ (H n t) (closedBall a (2*r))
  joint : ∀ᶠ n in atTop, ContinuousOn (uncurry (H n)) (univ ×ˢ closedBall a r)
  small : ∀ᶠ n in atTop, ∀ t, ∀ z ∈ closedBall a (2*r), ‖H n t z - c‖ ≤ δ*r/8
  out : ∀ᶠ n in atTop, ∀ t, ∀ z ∈ closedBall a r, H n t z ∈ E n z

theorem Anchor.follow (h : Anchor F D k a r δ) (s : Sheet F D) (hg : Family F D G)
    (hr : Reads F D G E) (hm : Middle E a (phaseMark F k a) r δ H) :
    ∃ f : ℕ → J → ℂ, ∀ᶠ n in atTop,
      Route (residual G k H n) (fun _ => a) r (f n) ∧
        ∀ t, turn (f n t) ∈ E n (f n t) := by
  apply eventual_select (P := fun n f => Route (residual G k H n) (fun _ => a) r f ∧
    ∀ t, turn (f t) ∈ E n (f t))
  filter_upwards [h.safe.move h.path s hg hr,hm.hol,hm.joint,hm.small,hm.out]
    with n hn ht hc hs he
  obtain ⟨f,hf,hu⟩ := hn (H n) ht (hc.mono fun _ hz => ⟨mem_univ _,hz⟩) hs
  exact ⟨f,hf,fun t => (hu t).mpr (he t _ (mem_closedBall.mpr (by
    linarith [show dist (f t) a ≤ r/2 from hf.near t, hf.pos])))⟩

theorem second_seam {fₙ gₙ : ℕ → J → ℂ}
    (hf : TendstoUniformly fₙ b atTop)
    (hr : ∀ᶠ n in atTop, Route (residual G k C n) b r (fₙ n))
    (ht : dist (b 0) a < R)
    (hm : ∀ᶠ n in atTop, Route (residual G k H n) (fun _ => a) R (gₙ n))
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b 0), H p.1 1 p.2 = C p.1 0 p.2) :
    ∀ᶠ n in atTop, fₙ n 0 = gₙ n 1 := by
  have hu := hf.tendsto_at 0
  apply attach_limit (t := 0) (s := 1) (b := b) hu hm ht
  filter_upwards [hr,(tendsto_id.prodMk hu).eventually he] with n hn he'
  change H n 1 (fₙ n 0) = C n 0 (fₙ n 0) at he'
  rw [residual,he']; exact hn.root 0

end LeanLibrary.EscapePaths

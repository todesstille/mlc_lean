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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

theorem LocalLift.attach (h : LocalLift a G f C W) {t : J} {x : ℕ → ℂ → ℂ}
    (hx : Tendsto (uncurry x) (nearby a) (𝓝 (f t)))
    (he : ∀ᶠ p in nearby a, G p.1 (p.2,x p.1 p.2) = W p.1 t p.2) :
    ∀ᶠ p in nearby a, x p.1 p.2 = C p.1 t p.2 := by
  obtain ⟨ε,hε,hu⟩ := h.only
  filter_upwards [hu,he,hx.eventually (closedBall_mem_nhds _ hε)] with p hp hv hz
  exact hp t _ hz hv

theorem LocalLift.out (h : LocalLift a G f C W) (hf : RegularPath F D f q)
    (s : Sheet F D) (hr : Reads F D G E) (hw : ∀ᶠ p in nearby a, ∀ t, W p.1 t p.2 ∈ E p.1 p.2) :
    ∀ᶠ p in nearby a, ∀ t, C p.1 t p.2 ≠ 0 ∧ C p.1 t p.2 ∈ E p.1 p.2 := by
  have hp := h.path.transfer
    (P := fun p => p.2.2 ≠ 0 ∧ (p.2.2 ∈ E p.1 p.2.1 ↔ G p.1 p.2 ∈ E p.1 p.2.1))
    (fun t => ((continuous_snd.continuousAt.tendsto.comp tendsto_snd).eventually
      (eventually_ne_nhds (hf.nonzero s t))).and (hr a _ (hf.inside t) (hf.nonzero s t)
      (hf.regular_at t).1))
  filter_upwards [hp,hw,h.value] with p hh hv he t
  exact ⟨(hh t).1,(hh t).2.mpr (by rw [he]; exact hv t)⟩

/-- All the specified regular preimages can be continued by a finite
lift near a unit phase. The last point agrees with the prescribed
end slice, even if the lift and the slice are built independently. -/
theorem BoundaryLoop.motion (p : BoundaryLoop D b) (s : Sheet F D)
    (hc : IsPreconnected D) (h1 : (1:ℂ) ∈ D) (h : EndCharts F D)
    (hv : v ∈ D) (he : F v = target (b 0))
    (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1) (ha : turn a = 1) :
    ∃ Y X c r, Inverse F D Y ∧ c ∉ D ∧ RightInverse F D Y X c r ∧
      ∀ᶠ n : ℕ in atTop, ∃ f C, RegularPath F D f (repeatTarget b n) ∧ f 0 = v ∧
        f 1 = X (b 0+n) ∧ LocalLift a G f C (laps W n) ∧
        (∀ᶠ p in nearby a, ∀ t, C p.1 t p.2 ≠ 0 ∧ C p.1 t p.2 ∈ E p.1 p.2) ∧
        (∀ᶠ p in nearby a, G p.1 (p.2,C p.1 0 p.2) = W p.1 0 p.2) ∧
        ∀ x : ℕ → ℂ → ℂ, Tendsto (uncurry x) (nearby a) (𝓝 (X (b 0+n))) →
          (∀ᶠ p in nearby a, G p.1 (p.2,x p.1 p.2) = W p.1 0 p.2) →
          ∀ᶠ p in nearby a, x p.1 p.2 = C p.1 1 p.2 := by
  obtain ⟨Y,X,c,r,hi,hc',hx,hh⟩ := p.preimage s hc h1 h hv he
  refine ⟨Y,X,c,r,hi,hc',hx,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨f,hf,h0,hend⟩ := hn
  have ht := hw.laps hm n
  obtain ⟨C,hC⟩ := hf.lift s (hg.at_root ha) (ht.near a)
  refine ⟨f,C,hf,h0,hend,hC,hC.out hf s hr (ht.external a),?_,?_⟩
  · filter_upwards [hC.value] with p hp
    simpa using hp 0
  · intro x hl he'
    apply hC.attach
    · rwa [hend]
    · simpa using he'

end LeanLibrary.EscapePaths

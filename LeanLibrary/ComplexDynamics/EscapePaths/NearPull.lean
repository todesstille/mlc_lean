module

public import LeanLibrary.ComplexDynamics.EscapePaths.RootFamily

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

theorem RootFamily.window (h : RootFamily a F D G) (hw : Window F D (range b) r δ)
    (hb : Continuous b) (ht : NearPath a (F ∘ b) W) :
    ∃ ρ > 0, ∀ᶠ n in atTop, PullWindow F D b (G n) (W n) (ball a ρ) r δ := by
  have he : 0 < δ*r/8 := by have := hw.pos; have := hw.lower; positivity
  obtain ⟨ρ,hρ,hh⟩ := near_disk (((h.compact hw.regular (disks_compact hb r)
    (fit_disks hw) he).and (ht.limit _ he)).and (ht.hol.and ht.joint_at))
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hh] with n hn
  refine ⟨hw,hb,isOpen_ball,fun z hz => ((hn z.1 hz.1).1.1 _ hz.2).1,
    fun t z hz => (hn z hz).2.1 t,fun z hz => ((hn z.2 hz.2).2.2 z.1).continuousWithinAt,?_⟩
  intro t z hz w hw'
  have hu : ‖G n (z,w) - F w‖ ≤ δ*r/8 := ((hn z hz).1.1 _ (mem_iUnion.mpr ⟨t,hw'⟩)).2
  have hv : ‖W n t z - F (b t)‖ ≤ δ*r/8 := (hn z hz).1.2 t
  rw [show G n (z,w) - W n t z - (F w - F (b t)) =
      (G n (z,w) - F w) - (W n t z - F (b t)) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

theorem RootFamily.pull (h : RootFamily a F D G) (hw : Window F D (range b) r δ)
    (hb : Continuous b) (ht : NearPath a (F ∘ b) W) :
    ∃ C, NearPath a b C ∧ ∀ᶠ p in nearby a, ∀ t,
      G p.1 (p.2,C p.1 t p.2) = W p.1 t p.2 ∧
        ∀ w ∈ closedBall (b t) (2*r), G p.1 (p.2,w) = W p.1 t p.2 → w = C p.1 t p.2 := by
  obtain ⟨ρ,hρ,hh⟩ := h.window hw hb ht
  choose! C hC using fun n (hn : PullWindow F D b (G n) (W n) (ball a ρ) r δ) => hn.pulls
  have hp : ∀ᶠ p in nearby a,
      PullWindow F D b (G p.1) (W p.1) (ball a ρ) r δ ∧ p.2 ∈ ball a ρ :=
    (tendsto_fst.eventually hh).and (tendsto_snd.eventually (ball_mem_nhds _ hρ))
  refine ⟨C,⟨hb,hp.mono fun p h' t => (hC p.1 h'.1).analytic t _ h'.2,
    ⟨ρ,hρ,hh.mono fun n hn => (hC n hn).joint hn⟩,?_⟩,?_⟩
  · intro ε hε
    have hd := hw.lower
    have he : 0 < ε*δ/4 := by positivity
    have hu := h.compact hw.regular (disks_compact hb r) (fit_disks hw) he
    filter_upwards [hu,ht.limit _ he,hp] with p ha hW h₀ t
    have hs := (hC p.1 h₀.1).bound h₀.1 t h₀.2 (mem_closedBall_self hw.pos.le)
    have h₁ := (ha (b t) (mem_iUnion.mpr ⟨t,mem_closedBall_self
      (show 0 ≤ 2*r by linarith [hw.pos])⟩)).2
    have h₂ : ‖W p.1 t p.2 - F (b t)‖ ≤ ε*δ/4 := hW t
    rw [← dist_eq_norm]
    refine hs.trans ((div_le_iff₀ hd).mpr ?_)
    have hl := norm_sub_le (G p.1 (p.2,b t) - F (b t)) (W p.1 t p.2 - F (b t))
    rw [sub_sub_sub_cancel_right] at hl
    linarith
  · filter_upwards [hp] with p h₀ t
    exact ⟨(hC _ h₀.1).eqn _ h₀.2,fun w hw' he =>
      ((hC _ h₀.1).solves t).unique _ h₀.2 _ hw' (sub_eq_zero.mpr he)⟩

end LeanLibrary.EscapePaths

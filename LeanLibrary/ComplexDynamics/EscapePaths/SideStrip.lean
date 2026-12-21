module

public import LeanLibrary.ComplexDynamics.EscapePaths.WingLimit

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


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}

variable {Z₁ : ℂ → ℂ} {b₀ : ℂ} {σ : J → J}


def sideStrip (η₀ : ℂ) (R : ℝ) :=
  comap (fun z : ℂ => (η₀*z).im) atTop ⊓ 𝓟 {t : ℂ | |t.re| ≤ R}

theorem side_high (η₀ : ℂ) (R T : ℝ) : ∀ᶠ z in sideStrip η₀ R, z ∈ side η₀ T :=
  ((tendsto_comap (f := fun z : ℂ => (η₀*z).im)).eventually
    (eventually_gt_atTop T)).filter_mono inf_le_left

theorem side_re (η₀ : ℂ) (R : ℝ) : ∀ᶠ z in sideStrip η₀ R, |z.re| ≤ R :=
  (show ∀ᶠ z in 𝓟 {t : ℂ | |t.re| ≤ R}, |z.re| ≤ R from
    mem_principal.mpr Subset.rfl).filter_mono inf_le_right

theorem LogSheet.horizontal (h : LogSheet X V g s η₀ r)
    (hd : Bornology.IsBounded V) (w : ℂ) (R : ℝ) :
    Tendsto (fun z => dist (g (z+w)) (g z)) (sideStrip η₀ R) (𝓝 0) := by
  obtain ⟨M,hM⟩ := hd.exists_norm_le
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨T,hT⟩ := exists_gt (max ‖w‖ (2*M*‖w‖/ε))
  have hw := (le_max_left ..).trans_lt hT
  have hp := (norm_nonneg _).trans_lt hw
  filter_upwards [side_high η₀ R (r+T)] with z hz
  have hb : ball z T ⊆ side η₀ r := by
    intro x hx
    have hh := (abs_im_le_norm (η₀*x-η₀*z)).trans_lt (by
      rw [← mul_sub,norm_mul,show ‖η₀‖ = 1 by rcases h.sign with hh|hh <;> simp [hh],
        one_mul,← dist_eq_norm]; exact hx)
    rw [sub_im] at hh
    change r < (η₀*x).im
    linarith [(abs_lt.mp hh).1,show r+T < (η₀*z).im from hz]
  have hm : MapsTo g (ball z T) (closedBall (g z) (2*M)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hM _ (h.inside (hb hx)), hM _ (h.inside (hb (mem_ball_self hp)))])
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (h.hol.mono hb).differentiableOn hm (show z+w ∈ ball z T by simpa using hw)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply hh.trans_lt
  ·
      rw [dist_eq_norm,add_sub_cancel_left,div_mul_eq_mul_div,div_lt_iff₀ hp]
      linarith [(div_lt_iff₀ he).mp ((le_max_right ..).trans_lt hT)]

end LeanLibrary.EscapePaths

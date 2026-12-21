module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstDeparture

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


/-- Work in the incoming clock, with the two orientations and the
two logarithmic ends kept separate. -/
def side (η₀ : ℂ) (r : ℝ) := {z : ℂ | r < (η₀*z).im}

theorem side_open (η₀ : ℂ) (r : ℝ) : IsOpen (side η₀ r) :=
  isOpen_lt continuous_const (continuous_im.comp (continuous_const.mul continuous_id))

theorem side_convex (η₀ : ℂ) (r : ℝ) : Convex ℝ (side η₀ r) := by
  let T : ℂ →ₗ[ℝ] ℂ := LinearMap.mul ℝ ℂ η₀
  exact (high_convex r).linear_preimage T

theorem side_shift (h : η₀ = 1 ∨ η₀ = -1) (u : ℂ) (m : ℤ) :
    u+m ∈ side η₀ r ↔ u ∈ side η₀ r := by
  rcases h with rfl|rfl <;> simp [side]

theorem side_one (h : η₀ = 1 ∨ η₀ = -1) (hu : u ∈ side η₀ r) :
    u+1 ∈ side η₀ r := by simpa using (side_shift h u 1).mpr hu

theorem side_regular (hs : s = 1 ∨ s = -1) (h : η₀ = 1 ∨ η₀ = -1)
    (hr : 0 ≤ r) (hu : u ∈ side η₀ r) : target (s*u) ∈ regular_values := by
  refine ⟨Complex.exp_ne_zero _,fun he => ?_⟩
  obtain ⟨m,hm⟩ := turn_one_iff.mp he
  have hh : (s*u).im = 0 := by
    have := congrArg Complex.im hm
    simpa only [neg_im,intCast_im,neg_eq_zero] using this
  have hp := hr.trans_lt (show r < (η₀*u).im from hu)
  rcases h with rfl|rfl <;> rcases hs with rfl|rfl <;> simp_all

structure LogSheet (X : ℂ → ℂ) (V : Set ℂ) (g : ℂ → ℂ) (s η₀ : ℂ) (r : ℝ) : Prop where
  sign : η₀ = 1 ∨ η₀ = -1
  nonneg : 0 ≤ r
  hol : AnalyticOnNhd ℂ g (side η₀ r)
  inside : MapsTo g (side η₀ r) V
  right : ∀ t ∈ side η₀ r, X (g t) = target (s*t)
  away : ∃ δ > 0, ∀ t ∈ side η₀ r, δ ≤ ‖g t‖

theorem LogSheet.small_segment (h : LogSheet X V g s η₀ r) (hd : Bornology.IsBounded V) :
    ∃ u ∈ side η₀ r, MapsTo g (closedBall u 1) (ball (g u) ‖g u‖) := by
  obtain ⟨δ,hδ,hl⟩ := h.away
  obtain ⟨M,hM⟩ := hd.exists_norm_le
  obtain ⟨R,hR⟩ := exists_gt (max 1 (2*M/δ))
  have hr := (le_max_left _ _).trans_lt hR
  have hr' := (le_max_right _ _).trans_lt hR
  let u := η₀ * ((r+R+1:ℝ) * I)
  have he : (η₀*u).im = r+R+1 := by
    rcases h.sign with hh|hh <;> simp [u,hh]
  have hu : u ∈ side η₀ r := show r < (η₀*u).im by linarith
  have hB : ball u R ⊆ side η₀ r := by
    intro z hz
    have ha := (abs_im_le_norm (η₀*z-η₀*u)).trans_lt (by
      rw [← mul_sub,norm_mul,show ‖η₀‖ = 1 by rcases h.sign with hh|hh <;> simp [hh],
        one_mul,← dist_eq_norm]; exact hz)
    rw [sub_im] at ha
    change r < (η₀*z).im
    linarith [(abs_lt.mp ha).1]
  have hm : MapsTo g (ball u R) (closedBall (g u) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hM _ (h.inside (hB hz)),hM _ (h.inside hu)])
  refine ⟨u,hu,?_⟩
  intro z hz
  have hp : 0 < R := by linarith
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (h.hol.mono hB).differentiableOn hm (closedBall_subset_ball hr hz)
  have hu' := hl u hu
  have hh' : 2*M/R < δ := (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hδ).mp hr'])
  have hm' : 0 ≤ 2*M/R := div_nonneg (by linarith [hM _ (h.inside hu)]) hp.le
  exact hh.trans_lt ((mul_le_of_le_one_right hm' (mem_closedBall.mp hz)).trans_lt
    (hh'.trans_le hu'))

end LeanLibrary.EscapePaths

module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortLift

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


structure PortDisk (v : ℂ) (A : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  local_log : LocalLog A v (2*r)
  small : ∀ x ∈ ball v (2*r), ∀ y ∈ ball v (2*r), ‖A x - A y‖ < 1

theorem port_in (hv : v ≠ 0) (hV : V ∈ 𝓝 v) :
    ∃ r > 0, ball v (2*r) ⊆ V ∧ ∃ A, PortDisk v A r := by
  obtain ⟨A,R,h⟩ := local_log hv
  obtain ⟨ρ,hρ,hh⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hV ((h.hol v (mem_closedBall_self h.pos.le)).continuousAt
      (ball_mem_nhds (A v) (show (0:ℝ) < 1/2 by norm_num))))
  obtain ⟨r,hr,hr'⟩ := exists_between (half_pos (lt_min h.pos hρ))
  have hl := closedBall_subset_closedBall (x := v) (by linarith [min_le_left R ρ] : 2*r ≤ R)
  have he := ball_subset_ball (x := v) (by linarith [min_le_right R ρ] : 2*r ≤ ρ)
  refine ⟨r,hr,(he.trans hh).trans inter_subset_left,A,hr,
    ⟨by linarith,h.hol.mono hl,fun _ hz => h.right _ (hl hz)⟩,?_⟩
  intro x hx y hy
  rw [← dist_eq_norm]
  linarith [mem_ball.mp (hh (he hx)).2,mem_ball.mp (hh (he hy)).2,
    dist_triangle_right (A x) (A y) (A v)]

theorem port_disk (hv : v ∈ regular_values) :
    ∃ r > 0, ball v (2*r) ⊆ regular_values ∧ ∃ A, PortDisk v A r :=
  port_in hv.1 (values_open.mem_nhds hv)

theorem signed_minus (hs : s = 1 ∨ s = -1) (w : ℂ) (i : ℕ) (c : ℂ) :
    target (s*(w-i)+c) = target (s*w+c) := by
  rcases hs with rfl|rfl
  · rw [one_mul,one_mul,sub_add_eq_add_sub,sub_eq_add_neg,← Int.cast_natCast,← Int.cast_neg,
      target_shift]
  rw [neg_one_mul,neg_one_mul,neg_sub,sub_eq_neg_add,add_right_comm,← Int.cast_natCast,
    target_shift]

theorem unmarked_inlet (hs : s = 1 ∨ s = -1)
    (hu : target (s*z) ∈ regular_values) (i : ℕ) : z ≠ i := by
  intro he
  apply hu.2
  rw [he,← zero_add (i:ℂ),signed_shift hs,mul_zero,target,neg_zero,turn_jet.2.1]

def portLog (s : ℂ) (A : ℂ → ℂ) (u z x : ℂ) := z+1+s*(A x - A u)


theorem PortDisk.clocks (h : PortDisk v A r) (hs : s = 1 ∨ s = -1)
    (hu : u ∈ ball v r) (hz : z ∈ inlet) (he : u = target (s*z)) :
    AnalyticOnNhd ℂ (portLog s A u z) (ball v (2*r)) ∧
    MapsTo (portLog s A u z) (ball v (2*r)) inlet ∧
    portLog s A u z u = z+1 ∧ ∀ x ∈ ball v (2*r), target (s*portLog s A u z x) = x := by
  have hu' := ball_subset_ball (show r ≤ 2*r by linarith [h.pos]) hu
  refine ⟨fun x hx => analyticAt_const.fun_add (analyticAt_const.fun_mul
    ((h.local_log.hol _ (ball_subset_closedBall hx)).fun_sub analyticAt_const)),?_,
    by simp [portLog],?_⟩
  · intro x hx
    have hh := (abs_re_le_norm (s*(A x - A u))).trans_lt (by
      rw [norm_mul,show ‖s‖ = 1 by rcases hs with rfl|rfl <;> simp,one_mul]
      exact h.small _ hx _ hu')
    change 0 < (z+1+s*(A x-A u)).re
    rw [add_re,add_re,one_re]; linarith [(abs_lt.mp hh).1,show 0 < z.re from hz]
  intro x hx
  have hx' := h.local_log.right x (ball_subset_closedBall hx)
  have he' : target (s*(z+1)) = target (A u) := by
    rw [h.local_log.right u (ball_subset_closedBall hu'),he]
    simpa using signed_shift hs z 1
  obtain ⟨m,hm⟩ := target_diff he'
  rw [portLog,mul_add,← mul_assoc,show s*s = 1 by rcases hs with rfl|rfl <;> simp,
    one_mul,hm,show A u+m+(A x-A u) = A x+m by ring,target_shift,hx']

end LeanLibrary.EscapePaths

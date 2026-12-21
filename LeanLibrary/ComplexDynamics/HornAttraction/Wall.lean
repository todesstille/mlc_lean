module

public import LeanLibrary.ComplexDynamics.HornAttraction.Pullback

/-! HornAttraction — Wall. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAttraction

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

def wall := Real.exp (2*Real.pi*Real.pi)

theorem wall_gt : 1 < wall := Real.one_lt_exp_iff.mpr (by positivity)

theorem wall_free (hz : z ∈ projected) : ‖z‖ ≠ wall := by
  rcases hz with rfl|⟨t,ht,rfl⟩
  · rw [norm_zero]; exact (zero_lt_one.trans wall_gt).ne
  rw [turn_norm,wall]
  intro he
  have hh : t.im = -Real.pi := by
    have := Real.exp_injective he
    apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    linarith
  have hp := positive_line hh
  rw [green,at_cusp] at hp
  exact hp.ne' (ExternalPotential.potential_zero.mpr (stays_filled ht))

theorem inside (hc : IsPreconnected U) (hh : ContinuousOn h U)
    (hx : x ∈ U) (ha : ‖h x‖ < 1) (hm : MapsTo h U projected) :
    ∀ z ∈ U, ‖h z‖ < wall := by
  intro z hz
  by_contra! hh'
  obtain ⟨w,hw,he⟩ := hc.intermediate_value hx hz hh.norm
    (show wall ∈ Icc ‖h x‖ ‖h z‖ from ⟨(ha.trans wall_gt).le,hh'⟩)
  exact wall_free (hm hw) he

theorem inverse_slope (hs : avoidsMark S) (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (ball x r)) (hm : MapsTo g (ball x r) S)
    (ha : ‖a‖ < 1) (hn : 0 < n) (he : full^[n] a = g x) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball x r) ∧ h x = a ∧
      (∀ z ∈ ball x r, full^[n] (h z) = g z) ∧ ‖deriv h x‖ ≤ 2*wall/r := by
  obtain ⟨H,hH,hi,hh⟩ := pullback hs isOpen_ball (convex_ball x r) hg hm
    (mem_ball_self hr) he
  have hp : MapsTo H (ball x r) projected := by
    intro z hz
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hh' := hh z hz
    rw [iterate_succ_apply] at hh'
    apply valid
    exact (free_after hs (show full^[k] (full (H z)) ∈ S by rw [hh']; exact hm hz)).1
  have hb := inside isPreconnected_ball hH.continuousOn (mem_ball_self hr) (by rwa [hi]) hp
  refine ⟨H,hH,hi,hh,Complex.norm_deriv_le_div_of_mapsTo_ball hH.differentiableOn ?_ hr⟩
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  linarith [hb z hz,hb x (mem_ball_self hr),norm_sub_le (H z) (H x)]

end LeanLibrary.HornAttraction

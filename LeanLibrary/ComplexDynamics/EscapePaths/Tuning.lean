module

public import LeanLibrary.ComplexDynamics.EscapePaths.Arm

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

/-- The integer part of the ordinary passage has been absorbed into
both indices, so the passage time at z is exactly k-z. -/
def tune (a : ℂ) (k : ℕ) (z : ℂ) := a + ((k:ℂ)-z)⁻¹

theorem tune_step (a z : ℂ) (k : ℕ) : tune a (k+1) (z+1) = tune a k z := by
  simp [tune]

theorem tune_large (hk : R + 1 < (k:ℝ)) (hz : ‖u‖ ≤ R) :
    (k:ℂ) - u ≠ 0 ∧ dist (tune a k u) a ≤ ((k:ℝ)-R)⁻¹ ∧ ‖tune a k u‖ ≤ ‖a‖ + 1 := by
  have hh : (k:ℝ)-R ≤ ‖(k:ℂ)-u‖ := by
    have H := norm_sub_norm_le (k:ℂ) u
    rw [Complex.norm_natCast] at H
    linarith
  have hp : 1 < (k:ℝ)-R := by linarith
  have he : dist (tune a k u) a ≤ ((k:ℝ)-R)⁻¹ := by
    rw [tune,dist_eq_norm,add_sub_cancel_left,norm_inv]
    exact inv_anti₀ (by linarith : 0 < (k:ℝ)-R) hh
  have hl : ((k:ℝ)-R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp.le
  exact ⟨norm_pos_iff.mp (by linarith),he,by
    have H := dist_triangle (tune a k u) a 0
    rw [dist_zero_right,dist_zero_right] at H
    linarith⟩

theorem tune_analytic (hk : R+1 < (k:ℝ)) (hz : ‖u‖ ≤ R) :
    AnalyticAt ℂ (tune a k) u :=
  analyticAt_const.add ((analyticAt_const.sub analyticAt_id).inv
    (tune_large (a := a) hk hz).1)

theorem tune_limit (a : ℂ) (h : Bornology.IsBounded K) :
    TendstoUniformlyOn (tune a) (fun _ => a) atTop K := by
  obtain ⟨B,hB⟩ := h.exists_norm_le
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  have hm := (hh.atTop_add (tendsto_const_nhds (x := -B))).inv_tendsto_atTop
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hh.eventually (eventually_gt_atTop (B+1)),hm.eventually (gt_mem_nhds he)]
    with k hk hn z hz
  rw [dist_comm]
  exact ((tune_large hk (hB z hz)).2.1).trans_lt (by simpa [sub_eq_add_neg] using hn)

end LeanLibrary.EscapePaths

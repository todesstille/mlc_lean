module

public import LeanLibrary.ComplexDynamics.TransitStrip.Damping

/-! TransitStrip — Crossing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitStrip

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

theorem reciprocal_large (hw : w ∈ basin) (he : dist w (1/2) < 1/24) :
    24 < ‖recPos w 0‖ := by
  have hn : w ≠ 1/2 := by
    intro h
    exact CuspInterior.not_inside (by rw [interior_basin,← h]; exact hw)
  rw [recPos,centered,iterate_zero_apply,norm_neg,norm_inv,
    lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  simpa only [dist_eq_norm,one_div] using he

theorem crossing_forbidden (ht : t.im = 0) (hw : w ∈ escaping t 1)
    (he : dist w (1/2) < 1/24) (hr : 4 ≤ (recPos w 0).re) :
    6 < (recPos w 0).re := by
  have hp := reciprocal_large (show w ∈ basin from hw.1 0 Nat.one_pos) he
  have hb := imaginary_bound hr
  have hc := coord_strip ht hw
  have hm := Complex.norm_le_abs_re_add_abs_im (recPos w 0)
  rw [abs_of_pos (by linarith : 0 < (recPos w 0).re)] at hm
  rw [abs_of_neg hc.2] at hb
  linarith [Real.pi_lt_four,hc.1]

theorem slow (hw : w ∈ basin) (he : dist w (1/2) < 1/24) :
    (recPos (Q w) 0).re ≤ (recPos w 0).re + 2 := by
  have ha := reciprocal_large hw he
  have hb : 1 < ‖recPos w 0 - 1‖ := by
    have := norm_sub_norm_le (recPos w 0) 1
    rw [norm_one] at this
    linarith
  have hp := Complex.re_le_norm (recPos w 0 - 1)⁻¹
  rw [norm_inv] at hp
  have he' : (recPos w 0 - 1)⁻¹.re ≤ 1 := hp.trans (inv_le_one_of_one_le₀ hb.le)
  have hn : ∀ i, centered w i ≠ 0 := by
    intro i hi
    have hc : Q^[i] w ∈ basin :=
      incoming_iff.mp ⟨_,repeated_shift (represents hw) i⟩
    rw [show Q^[i] w = 1/2 from sub_eq_zero.mp hi,← interior_basin] at hc
    exact not_inside hc
  change (recPos w (0+1)).re ≤ _
  rw [rec_step (hn _) (hn _),add_re,add_re,one_re]
  linarith

theorem forward_threshold (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ half)
    (h : ∀ n : ℕ, dist (F (2^n * w)) (1/2) < 1/24) :
    4 ≤ (recPos (F w) 0).re := by
  obtain ⟨_,hl⟩ := H.sheet.label
  have hex : ∃ n, 4 ≤ (recPos (F w) n).re :=
    ((goes_right (H.sheet.inside hw)).eventually (eventually_ge_atTop 4)).exists
  have hg (n : ℕ) : 2^n*w ∈ half ∧ Q^[n] (F w) = F (2^n*w) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_assoc,iterate_succ_apply',ih.2]
      exact ⟨double_half ih.1,H.doubles ih.1⟩
  by_contra! h₀
  obtain ⟨n,hn⟩ := hex
  refine hn.not_gt ?_
  clear hn
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have h₁ := slow (H.sheet.inside (hg n).1) (h n)
    have h₂ := crossing_forbidden ht (hl.carries (hg (n+1)).1) (h (n+1))
    rw [← (hg n).2,← iterate_succ_apply' Q] at h₁
    rw [← (hg (n+1)).2] at h₂
    change (recPos (F w) (n+1)).re ≤ (recPos (F w) n).re + 2 at h₁
    change 4 ≤ (recPos (F w) (n+1)).re → 6 < (recPos (F w) (n+1)).re at h₂
    exact lt_of_not_ge fun hh => (h₂ hh).not_ge (by linarith)

end LeanLibrary.TransitStrip

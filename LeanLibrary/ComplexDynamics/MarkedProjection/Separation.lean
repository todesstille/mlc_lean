module

public import LeanLibrary.ComplexDynamics.HornAttraction.Result

/-! Recognizing the projected critical access along periodic Lavaurs charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedProjection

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

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

/-- Two points of the same positive slice cannot be related by a nonzero
forward iterate, even when the height is allowed to change. -/
def separated (F : ℂ → ℂ) := ∀ a b : ℝ, 0 < a → 0 < b → ∀ j : ℕ,
    Q^[j] (F a) = F b → j = 0 ∧ a = b

theorem doubles (H : Primary d u t F) (hw : w ∈ half) (j : ℕ) :
    (↑((2:ℝ)^j):ℂ)*w ∈ half ∧ Q^[j] (F w) = F (↑((2:ℝ)^j)*w) := by
  induction j with
  | zero => simp [hw]
  | succ j ih =>
    rw [iterate_succ_apply',ih.2,H.doubles ih.1,pow_succ',ofReal_mul,ofReal_ofNat,mul_assoc]
    exact ⟨double_half ih.1,rfl⟩

theorem first (hp : p ≠ 0) (H : Profile d u (label d p) 1 t 0 G) : separated G := by
  obtain ⟨l,F,_,hF,he,_⟩ := CuspChart.choice (a := p) H
  intro a b ha hb j hj
  rw [he _ (real_half ha),he _ (real_half hb)] at hj
  obtain ⟨hm,hk⟩ := doubles hF (translated p (real_half ha)) j
  have hh := hF.sheet.one hm (translated p (real_half hb)) (hk.symm.trans hj)
  have heq : j = 0 := by
    have hu := congrArg Complex.im hh
    rw [mul_im,ofReal_re,ofReal_im] at hu
    simp [CuspChart.offset] at hu
    have ht : (p:ℝ) * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hp) Real.two_pi_pos.ne'
    have hpow : (2:ℝ)^j = 1 := by
      apply mul_right_cancel₀ ht
      linear_combination hu
    by_contra hn
    exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hn).ne' hpow
  exact ⟨heq, by simpa [heq] using hh⟩

theorem commutes_iterate (t : ℂ) (hx : x ∈ basin) (n : ℕ) :
    Q^[n] x ∈ basin ∧ lavaurs t (Q^[n] x) = Q^[n] (lavaurs t x) := by
  induction n with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',JointTransit.commutes t ih.1,ih.2]
    exact ⟨(HornContinuation.basin_invariant _).mpr ih.1,rfl⟩

theorem predecessor (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) (k+1) t 0 G) :
    ∃ l F, StrictMono l ∧ Profile (d ∘ l) (u ∘ l) (label (d ∘ l) p) k t 0 F ∧
      ∀ w ∈ half, lavaurs t (G w) = F w := by
  obtain ⟨l,F,hl,hF⟩ := BottcherWindow.extract H.times H.phases H.unit (precursor H)
  have HH := subprofile H hl.tendsto_atTop
  have hs := (all_zero ht hp hk hF).2.secure hp hk
  refine ⟨l,F,hl,hF,fun w hw => ?_⟩
  simpa only [ofReal_zero,zero_add] using transfer hF HH hs (fun i => period p _) hw

theorem separates (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 G) : separated G := by
  induction k, hk using Nat.le_induction generalizing d u G with
  | base => exact first hp H
  | succ k hk ih =>
    obtain ⟨l,F,_,hF,he⟩ := predecessor hp ht hk H
    intro a b ha hb j h
    apply ih hF a b ha hb j
    rw [← he _ (real_half ha),← he _ (real_half hb)]
    have hi := ((all_zero ht hp (by omega) H).1 (real_half ha)).1 0 (by omega)
    change G a ∈ basin at hi
    rw [← (commutes_iterate t hi j).2,h]

end LeanLibrary.MarkedProjection

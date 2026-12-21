module

public import LeanLibrary.ComplexDynamics.PrimaryExitLimit.Result

/-! Confining the phase and excluding both displaced transit times. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryPhaseBounds

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily

theorem reflection_strip (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ B →
      plane n z ∉ mandelbrotSet → |z.im| ≤ 10 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp reflection
  filter_upwards [angle_small B hr,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop B)] with n hn hm
  intro z hz hc
  have he := h (hn z (mem_closedBall_zero_iff.mpr hz)).1
  have hi : closure mainCardioid ⊆ mandelbrotSet :=
    closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
  have hz' : z.im < 0 := lt_of_not_ge (fun e => hc (hi (BottomCut.upper_cardioid e)))
  let b := angle n z
  have hb : b ≠ 0 := by
    apply inv_ne_zero
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,natCast_re]
    linarith [re_le_norm z]
  obtain ⟨_,hs⟩ := flip_sum hb he.2.1
  have hh : (n:ℂ)-conj (z+CuspMirror.cost b) = (reflected b)⁻¹ := by
    rw [reflected,inv_neg,← map_inv₀,← map_natCast (conj : ℂ →+* ℂ) n,
      ← map_sub,← map_neg]
    congr 1
    rw [← hs,show b⁻¹ = (n:ℂ)-z from inv_inv _]
    ring
  have hu : plane n (move n z) = conj (plane n z) := by
    change param (((n:ℂ)-conj (z+CuspMirror.cost b))⁻¹) = _
    rw [hh,inv_inv]
    exact he.1
  have hd : (move n z).im < 0 := by
    by_contra! h'
    apply hc
    apply hi
    apply TransitStrip.conjugate
    rw [← hu]
    exact BottomCut.upper_cardioid h'
  rw [move,conj_im,add_im] at hd
  have hx : ‖CuspMirror.cost (angle n z)‖ < ‖CuspMirror.cost 0‖ + 1 := he.2.2
  rw [cost_at_zero] at hx
  rw [abs_of_neg hz']
  linarith [im_le_norm (CuspMirror.cost (angle n z)),kappa_size.2.1]

theorem sides {L : ℕ} (hz : ‖z‖ = L) (hi : |z.im| ≤ 10) :
    ‖z+L-1‖ ≤ 21 ∨ ‖z-L-1‖ ≤ 21 := by
  have hr := abs_re_le_norm z
  have hs := norm_le_abs_re_add_abs_im z
  have hh (w : ℂ) (ha : |w.re| ≤ 10) (he : w.im = z.im) : ‖w-1‖ ≤ 21 := by
    have hu := norm_le_abs_re_add_abs_im w
    rw [he] at hu
    linarith [norm_sub_le w 1,norm_one (α := ℂ)]
  rcases le_total z.re 0 with h|h
  · rw [abs_of_nonpos h] at hr hs
    left
    apply hh
    · rw [add_re,natCast_re,abs_le];constructor <;> linarith
    · simp
  · rw [abs_of_nonneg h] at hr hs
    right
    apply hh
    · rw [sub_re,natCast_re,abs_le];constructor <;> linarith
    · simp

end LeanLibrary.PrimaryPhaseBounds

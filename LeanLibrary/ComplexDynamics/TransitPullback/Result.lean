module

public import LeanLibrary.ComplexDynamics.TransitPullback.Free

/-! TransitPullback — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitPullback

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

theorem connected_bound (hr : 0 < R) (hf : freeDisk (1/4) (Q^[n] x) R)
    (hb : ball (Q^[n] x) R ⊆ K) (hp : IsPreconnected S)
    (hx : x ∈ S) (hy : y ∈ S) (ht : thinImage (1/4) x n R S) :
    R * dist y x ≤ 8 * dist (Q^[n] y) (Q^[n] x) := by
  obtain ⟨H,h⟩ := disk_inverse hr hf
  obtain ⟨z,hz,rfl⟩ := connected_lift h hr hp hx ht hy
  have hh : MapsTo H unitBall (ball 0 4) := fun w hw => mem_ball_zero_iff.mpr
    (short ((filled_iter_iff _ _ _).mp (hb (inverse_range h hr hw))))
  have h₀ := (half_omit hz).1
  have he := RadialOscillation.local_oscillation h.analytic.differentiableOn hh
    zero_lt_one h₀
  rw [h.value,dist_zero_right] at he
  rw [h.identity z h₀,dist_eq_norm (Q^[n] x + R*z),add_sub_cancel_left,
    norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  nlinarith [mul_le_mul_of_nonneg_left he hr.le]

theorem uniform_pullback (hy : y ∈ basin) (ha : 0 < a) :
    ∃ (m : ℕ) (b : ℝ), 0 < b ∧ ∀ (n : ℕ), m ≤ n →
      ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, dist (Q^[n] w) y < b) →
        ∀ x ∈ S, ∀ z ∈ S, dist z x < a := by
  obtain ⟨m,c,R,hc,hr,hf⟩ := late_free hy
  have hq : Continuous Q := by unfold quadraticMap; fun_prop
  have hu : countableFibers (Q^[m]) univ := fun z =>
    (step_countable m (countable_singleton z)).mono fun _ hz => hz.2
  obtain ⟨δ,hδ,hd⟩ := small_image (hq.iterate m) hu (filled_compact (1/4))
    (lt_min (half_pos hr) (show 0 < R*a/8 by positivity))
  refine ⟨m,min c (δ/2),lt_min hc (half_pos hδ),fun n hn S hp he x hx z hz => ?_⟩
  let j := n-m
  have ht (w : ℂ) (hw : w ∈ S) : dist (Q^[m] (Q^[j] w)) y < min c (δ/2) := by
    rw [← iterate_add_apply,show m+j = n by unfold j;omega]
    exact he w hw
  obtain ⟨hk,hfree,hb⟩ := hf _ (lt_min_iff.mp (ht x hx)).1
  have hh := hd _ _ (hp.image _ (hq.iterate j).continuousOn) (mem_image_of_mem _ hx) hk
    (by
      rintro _ ⟨w,hw,rfl⟩
      exact (dist_triangle_right _ _ y).trans_lt ((add_lt_add
        (lt_min_iff.mp (ht w hw)).2 (lt_min_iff.mp (ht x hx)).2).trans_eq (add_halves δ)))
  have ht' : thinImage (1/4) x j R S := fun w hw =>
    (lt_min_iff.mp (hh _ (mem_image_of_mem _ hw))).1
  have hb' := connected_bound hr hfree hb hp hx hz ht'
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith [(lt_min_iff.mp (hh _ (mem_image_of_mem _ hz))).2]

end LeanLibrary.TransitPullback

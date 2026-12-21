module

public import LeanLibrary.ComplexDynamics.TransitEnds.Left

/-! TransitEnds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitEnds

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

theorem strip_control (ha : 0 < a) :
    ∃ B > (0:ℝ), ∀ z : ℂ, a ≤ dist (trace z) (1/2) →
      -B ≤ z.re ∧ |z.im| ≤ B := by
  obtain ⟨C,hC,h⟩ := left_bound
  let R := 2*C/a^2+2
  have hr : 1 < R := by
    unfold R
    have : 0 < 2*C/a^2 := by positivity
    linarith
  have hh : 2*C/R < a^2 := by
    rw [div_lt_iff₀ (by linarith : 0 < R),mul_comm (a^2)]
    unfold R
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    nlinarith
  refine ⟨R+2*Real.pi,by linarith [Real.pi_pos],fun z hz => ?_⟩
  have hn : ¬ MapsTo trace (ball z R) (ball (0:ℂ) C) := fun hi =>
    (not_lt_of_ge (pow_le_pow_left₀ ha.le hz 2)) ((small hr hi).trans_lt hh)
  unfold MapsTo at hn
  obtain ⟨w,hw⟩ := not_forall.mp hn
  obtain ⟨hw,he⟩ := Classical.not_imp.mp hw
  have hm : ¬ (w.re ≤ 0 ∨ 2*Real.pi < |w.im|) :=
    fun ht => he (mem_ball_zero_iff.mpr (h w ht))
  push Not at hm
  have h₁ := (re_le_norm (w-z)).trans_lt (show ‖w-z‖ < R by rw [← dist_eq_norm]; exact mem_ball.mp hw)
  have h₂ := (abs_im_le_norm (w-z)).trans_lt (show ‖w-z‖ < R by rw [← dist_eq_norm]; exact mem_ball.mp hw)
  rw [sub_re] at h₁
  rw [sub_im,abs_lt] at h₂
  rw [abs_le]
  have hi := abs_le.mp hm.2
  exact ⟨by linarith [hm.1,Real.pi_pos],by constructor <;> linarith [hi.1,hi.2,h₂.1,h₂.2]⟩

theorem near_regular (hx : x ≠ 1/2) :
    ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∀ z : ℂ,
      dist (trace z) x < δ → -B ≤ z.re ∧ |z.im| ≤ B := by
  have ha := half_pos (dist_pos.mpr hx)
  obtain ⟨B,hB,h⟩ := strip_control ha
  refine ⟨B,hB,_,ha,fun z hz => h z ?_⟩
  linarith [dist_triangle_left x (1/2) (trace z),dist_comm x (trace z),
    dist_comm (1/2) (trace z)]

end LeanLibrary.TransitEnds

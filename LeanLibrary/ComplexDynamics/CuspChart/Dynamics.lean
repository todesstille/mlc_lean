module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Result

/-! The zero-angle chart intertwines doubling and the parabolic quadratic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspChart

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

theorem real_doubling (c e : ℂ) (he : ‖e‖ = 1) (hb : 0 < b) (ha : 0 < a) :
    quadraticMap c (chart c e b a) = chart c (e^2) b ((2*a+b*potential c 0 : ℝ):ℂ) := by
  have ht := lt_add_of_pos_right (potential c 0) (div_pos ha hb)
  have he₁ : b * (potential c 0 + a/b - potential c 0) = a := by field_simp; ring
  have he₂ : b * (2*(potential c 0 + a/b) - potential c 0) = 2*a+b*potential c 0 := by
    field_simp; ring
  have h₁ := real_point c e hb (potential c 0 + a/b)
  have h₂ := real_point c (e^2) hb (2*(potential c 0 + a/b))
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [h₁,h₂,upper_step he ht]

theorem doubling (H : Profile d u θ k t h F)
    (H' : Profile d u (fun i => (θ i)^2) k t h G) (hw : w ∈ half) :
    Q (F w) = G (2*w+h) := by
  have he (z : ℂ) (hz : z ∈ half) : 2*z+h ∈ half := by
    show 0 < (2*z+h).re
    simp only [add_re,two_mul,ofReal_re]
    linarith [show 0 < z.re from hz,H.nonnegative]
  refine match_real_axis (f := fun z => Q (F z)) (g := fun z => G (2*z+h)) ?_ ?_ ?_ hw
  · intro z hz
    unfold quadraticMap
    exact ((H.analytic z hz).pow 2).add analyticAt_const
  · intro z hz
    exact (H'.analytic _ (he z hz)).comp (f := fun z : ℂ => 2*z+h)
      (by fun_prop)
  intro a ha
  have hz : (a:ℂ) ∈ half := by simpa [half] using ha
  have hf := ((H.point hz).pow 2).add (RightAccess.to_cusp H.times H.phases)
  have hg := continuous_ofReal.continuousAt.tendsto.comp (H.critical.const_add (2*a))
  rw [ofReal_add,ofReal_mul,ofReal_ofNat] at hg
  exact tendsto_nhds_unique hf ((H'.moving (he _ hz) hg).congr fun i =>
    (real_doubling _ _ (H.unit i) (pos_factor _ _) ha).symm)

end LeanLibrary.CuspChart

module

public import LeanLibrary.ComplexDynamics.PerturbedRayWindow.Result

/-! Continue the parent lift and force the angular branch on a sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AngularReadback

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.SecondPhysicalWindow

open LeanLibrary.SatelliteReadback

open LeanLibrary.BottcherWindow LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.SmallAngularAccess LeanLibrary.CuspChart
variable {T : Set ℂ} {ε θ : ℝ}

open LeanLibrary.PerturbedRayWindow

open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterLevels
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {τ α β : ℝ} {r : ℕ}

/-- Analytic, injective physical chart on the complete phase disc. -/
theorem chart_domain (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) :
    let f := plane n ∘ phase e k
    IsOpen (f '' interior (disc D)) ∧ IsClosed (f '' disc D) := by
  intro f
  have hd : 0 < D := by linarith [b.large]
  have hu {s : ℂ} (hs : s ∈ disc D) : phase e k s ∈ ball (-1:ℂ) ρ :=
    centered.mpr (b.offset he hk hs)
  have ha : AnalyticOnNhd ℂ f (disc D) := by
    intro s hs
    exact (g.data.parameter (ball_subset_ball g.fits (hu hs))).comp (f := phase e k)
      ((regular_phase _).comp (f := detune e k) (FlightSelection.regular hd hs k e))
  refine ⟨?_,((isCompact_closedBall _ _).image_of_continuousOn ha.continuousOn).isClosed⟩
  rcases ha.is_constant_or_isOpen (convex_closedBall _ _).isPreconnected with ⟨w,hw⟩|ho
  · let z := -2*(D:ℂ)
    let s := z+((D/4:ℝ):ℂ)
    have hz : z ∈ disc D := mem_closedBall_self (by positivity)
    have hs : s ∈ disc D := by
      rw [disc,mem_closedBall,dist_eq_norm]
      simp [s,z,norm_real,Real.norm_eq_abs,abs_of_pos hd]
    have hh := hi (hu hz) (hu hs) ((hw _ hz).trans (hw _ hs).symm)
    have hx : detune e k z = detune e k s := add_left_cancel hh
    unfold detune at hx
    rw [div_eq_mul_inv,div_eq_mul_inv] at hx
    have hne : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
    have hy : z = s := sub_right_inj.mp (inv_injective (mul_left_cancel₀ hne hx))
    have ht : (D/4:ℝ) = 0 := by exact_mod_cast (show ((D/4:ℝ):ℂ) = 0 by
      exact add_left_cancel (hy.symm.trans (add_zero z).symm))
    linarith
  exact ho _ interior_subset isOpen_interior

theorem rotate_continuous (hu : ‖u‖ = 1) (ht : 0 < t) :
    Continuous fun α : ℝ => parameterRay (u * direction α) t := by
  have hh : Continuous fun α : ℝ => radiusPoint (u * direction α) t := by
    unfold radiusPoint direction
    fun_prop
  rw [continuous_iff_continuousAt]
  intro α
  have hα : ‖u * direction α‖ = 1 := by rw [norm_mul,hu,direction_norm,one_mul]
  exact (mandel_regular (ray_arg hα ht).1).1.continuousAt.comp
    (f := fun a => radiusPoint (u * direction a) t) hh.continuousAt

end LeanLibrary.AngularReadback

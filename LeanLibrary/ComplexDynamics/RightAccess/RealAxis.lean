module

public import LeanLibrary.ComplexDynamics.RightAccess.Motion

/-! RightAccess — RealAxis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RightAccess

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}


open LeanLibrary.LeftRay LeanLibrary.RealPassage LeanLibrary.TransitGreen LeanLibrary.TransitOrigin LeanLibrary.FlightVariation
open LeanLibrary.ParameterRoots LeanLibrary.CuspInterior

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.FlightTransport
open LeanLibrary.LiftedFamily LeanLibrary.CriticalShot LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

variable {B : ℝ} {d : ℕ → ℕ} {v : ℕ → ℂ} {ρ : ℕ → ℝ}

theorem real_ray (hr : c.im = 0) (ha : potential c 0 < a) :
    (upperRay c 1 a).im = 0 := by
  have he : conj (rayInput c 1 a) = rayInput c 1 a := by
    simp only [rayInput,radiusPoint,map_div₀,map_mul,map_one,conj_ofReal]
  have hi := high_unique (RealCoordinate.reflected hr (basin_series c)) (basin_series c)
    (upper_input (norm_one (α := ℂ)) ha).1
  simp only [Function.comp_apply,he] at hi
  apply conj_eq_iff_im.mp
  rw [upperRay,highPoint,map_div₀,map_mul,conj_ofReal,he,hi]

theorem to_cusp {ι : Type*} {l : Filter ι} {p : ι → ℕ} {y : ι → ℂ}
    (hd : Tendsto p l atTop) (hv : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => plane (p n) (y n)) l (𝓝 (1/4)) := by
  rw [← at_cusp]
  have hc : Continuous param := by unfold param CardioidPortrait.cardioidParam turn; fun_prop
  exact hc.continuousAt.tendsto.comp (parameter_convergence hd hv)

def point (n : ℕ) (t : ℝ) (s : ℂ) := upperRay (plane n s) 1 t

def free (B : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∀ s ∈ ball (0:ℂ) B, potential (plane n s) 0 < t

theorem motion (hn : B < (n:ℝ)) (he : free B n a) :
    DifferentiableOn ℂ (point n a) (ball 0 B) := by
  intro t ht
  have ht' := mem_ball_zero_iff.mp ht
  have ha : (n:ℂ)-t ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h,norm_natCast] at ht'
    exact hn.not_ge ht'.le
  have hb : DifferentiableAt ℂ (plane n) t := by
    unfold plane param CardioidPortrait.cardioidParam turn angle
    fun_prop (disch := assumption)
  exact ((analytic_ray (norm_one (α := ℂ)) (he t ht)).differentiableAt.comp t hb).differentiableWithinAt

end LeanLibrary.RightAccess

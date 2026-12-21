module

public import LeanLibrary.ComplexDynamics.Tuning.Multiplier

/-! The closed main cardioid in multiplier coordinates, including the cusp. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.CanonicalRays LeanLibrary.CardioidPortrait LeanLibrary.ClosedComponents

theorem disk_norm (ht : t ∈ closedDisk) : ‖t‖ ≤ 1 := by
  simpa only [closedDisk,mem_closedBall,dist_zero_right] using ht

theorem closed_cardioid_injective : InjOn cardioidParam closedDisk := by
  intro t ht u hu he
  have hf : (t-u)*(t+u-2) = 0 := by
    unfold cardioidParam at he
    linear_combination -4 * he
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  have hr := congrArg Complex.re (sub_eq_zero.mp h)
  norm_num at hr
  have ht' := disk_norm ht
  have hu' := disk_norm hu
  have hi := Complex.re_le_norm t
  have hj := Complex.re_le_norm u
  exact LeanLibrary.PrimaryLimbComponent.cardioid_circle_inj (by linarith) (by linarith) he

theorem cardioid_continuous : Continuous cardioidParam := by
  unfold cardioidParam
  fun_prop

theorem closed_cardioid_image : cardioidParam '' closedDisk = closure mainCardioid := by
  rw [cardioid_image]
  apply Subset.antisymm
  · rw [closedDisk,← closure_ball _ one_ne_zero]
    exact cardioid_continuous.continuousOn.image_closure
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image cardioid_continuous).isClosed

theorem cardioid_chart : ∃ e : closedDisk ≃ₜ closure mainCardioid,
    ∀ x : closedDisk, (e x : ℂ) = cardioidParam x :=
  compact_homeomorph (isCompact_closedBall _ _) cardioid_continuous.continuousOn
    closed_cardioid_injective closed_cardioid_image

theorem at_cusp : cardioidParam 1 = 1/4 := by unfold cardioidParam; norm_num

theorem cusp_parameter : (1/4 : ℂ) ∈ mandelbrotSet := by
  apply closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
  rw [← closed_cardioid_image]
  exact ⟨1,by simp [closedDisk],at_cusp⟩

end LeanLibrary.Tuning

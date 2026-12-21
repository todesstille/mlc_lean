module

public import LeanLibrary.ComplexDynamics.OrbitDirection.Series

/-! OrbitDirection — Orbit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitDirection

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

open LeanLibrary.LeftRay LeanLibrary.SignedTip

open LeanLibrary.RayWindow

open LeanLibrary.DyadicTrace
variable {Q : ℂ → ℂ}

open LeanLibrary.CriticalCoordinate LeanLibrary.RayLink

theorem nearby (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
      ‖OuterBridge.plane n t‖ ≤ 3/10 ∧ 19/20 ≤ basinRadius (OuterBridge.plane n t) := by
  have ha : Continuous param := by unfold param cardioidParam turn; fun_prop
  have h₀ : param 0 = 1/4 := by rw [param,turn_jet.2.1,at_cusp]
  have hr : basinRadius (param 0) = 1 := by
    apply (radius_iff _).mpr
    apply closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
    rw [← closed_cardioid_image,param,turn_jet.2.1]
    exact ⟨1,by simp [BoundaryExtension.closedDisk],rfl⟩
  have hh : ∀ᶠ a : ℂ in 𝓝 0, ‖param a‖ < 3/10 ∧ 19/20 < basinRadius (param a) :=
    (ha.continuousAt.norm.eventually (gt_mem_nhds (by change ‖param 0‖ < 3/10;rw [h₀];norm_num [norm_div]))).and
      ((continuous_basin_radius.comp ha).continuousAt.eventually (lt_mem_nhds
        (by change 19/20 < basinRadius (param 0);rw [hr];norm_num)))
  obtain ⟨r,hp,h⟩ := Metric.eventually_nhds_iff.mp hh
  filter_upwards [angle_small B hp] with n hn
  intro t ht
  have hv := h (hn t (mem_closedBall_zero_iff.mpr ht)).1
  exact ⟨hv.1.le,hv.2.le⟩

def addr (c : ℂ) (n : ℕ) := highIter c n (criticalCoord c)

theorem power (c : ℂ) (n : ℕ) :
    parameterCoord c ^ (2^n) = (basinRadius c:ℂ) * addr c n := by
  induction n with
  | zero => simp [addr,highIter,parameterCoord]
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,addr,addr,highIter,highIter,iterate_succ_apply',radiusStep]
    ring

theorem product (hc : c ∈ escapingParameters) (n : ℕ) :
    parameterCoord c ^ (2^n) * (quadraticMap c)^[n+1] 0 = basinSeries c (addr c n) := by
  obtain ⟨hz,he⟩ := critical_data hc
  have hh := high_iterate (basin_series c) hz n
  rw [he] at hh
  have hn : addr c n ≠ 0 := (step_domain c hz n).2
  rw [iterate_succ_apply,show quadraticMap c 0 = c by simp [quadraticMap],hh,power,
    highPoint,← show addr c n = highIter c n (criticalCoord c) from rfl,
    mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.mpr (basin_range c).1.ne') hn)]

theorem short (hc : c ∈ escapingParameters) (hn : ‖c‖ ≤ 3/10)
    (hr : 19/20 ≤ basinRadius c) (hv : 14/5 ≤ ‖(quadraticMap c)^[n+1] 0‖) :
    ‖parameterCoord c ^ (2^n)‖ ≤ 1/2 ∧
    1/2 < (parameterCoord c ^ (2^n) * (quadraticMap c)^[n+1] 0).re := by
  have hh := series_bound hn (basin_series c) _ (step_domain c (critical_data hc).1 n).1
  change ‖basinSeries c (addr c n)‖ ≤ 13/10 at hh
  rw [← product hc,norm_mul] at hh
  have hp := mul_le_mul_of_nonneg_left hv (norm_nonneg (parameterCoord c ^ (2^n)))
  refine ⟨by linarith,?_⟩
  rw [product hc]
  apply positive_half hn (basin_series c)
  have he : ‖parameterCoord c ^ (2^n)‖ ≤ 13/28 := by linarith
  rw [power,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (basin_range c).1] at he
  nlinarith [norm_nonneg (addr c n)]

end LeanLibrary.OrbitDirection

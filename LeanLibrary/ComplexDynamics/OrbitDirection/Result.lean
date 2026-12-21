module

public import LeanLibrary.ComplexDynamics.OrbitDirection.Orbit

/-! OrbitDirection — Result. -/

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

theorem scale_image (ha : Accurate a) (hz : 2 ≤ ‖z‖^2) (hb : ‖z‖ ≤ 8) :
    14/5 ≤ ‖RayWindow.image a z‖ ∧ ‖RayWindow.image a z-27/16*z^2‖ ≤ 3/4 := by
  let v := 27/16*z^2
  have he : ‖v‖ = 27/16*‖z‖^2 := by unfold v;rw [norm_mul,norm_div,norm_ofNat,norm_ofNat,norm_pow]
  have hs : ‖v+1/2‖ ≤ 110 := by
    have hh := norm_add_le v (1/2)
    rw [norm_div,norm_one,norm_ofNat] at hh
    nlinarith [norm_nonneg z]
  have hl := norm_le_norm_sub_add v (-(1/2:ℂ))
  rw [sub_neg_eq_add,norm_neg,norm_div,norm_one,norm_ofNat] at hl
  have hu := norm_sub_norm_le (1:ℂ) (turn a)
  rw [norm_one,norm_sub_rev] at hu
  constructor
  · rw [RayWindow.image,norm_mul]
    change 14/5 ≤ ‖turn a‖*‖v+1/2‖
    have hh : 999/1000 ≤ ‖turn a‖ := by linarith [ha.2.1]
    linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (v+1/2))]
  · rw [show RayWindow.image a z-27/16*z^2 = (turn a-1)*(v+1/2)+1/2 by
          unfold RayWindow.image v;ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_div,norm_one,norm_ofNat]
    linarith [mul_le_mul ha.2.1 hs (norm_nonneg _) (by norm_num)]

/-- On the outer part of every sheet the harmonic angle, multiplied
by 2^n, differs from the negative double of the target argument by
strictly less than a quarter-turn, modulo one turn. -/
theorem direction (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P}, Sheet n B K P → ∀ z ∈ K,
      2 ≤ ‖z‖^2 → ‖z‖ ≤ 8 →
      let c := OuterBridge.plane n (P z)
      c ∈ escapingParameters ∧ 0 < (parameterCoord c ^ (2^n) * z^2).re := by
  filter_upwards [nearby B,accurate_angles B] with n hn hm
  intro K P hp z hz hl hu c
  obtain ⟨hb,hr⟩ := hn _ (hp.small z hz)
  have he : 14/5 ≤ ‖(quadraticMap c)^[n+1] 0‖ ∧
      ‖(quadraticMap c)^[n+1] 0 - 27/16*z^2‖ ≤ 3/4 := by
    unfold c
    rw [image_eq hp hz]
    exact scale_image (hm _ (hp.small z hz)) hl hu
  have hc : c ∈ escapingParameters := by
    intro h
    linarith [he.1,radius_two h ((filled_iter_iff c _ (n+1)).mpr (mem_mandelbrotSet_iff.mp h))]
  refine ⟨hc,?_⟩
  obtain ⟨h₁,h₂⟩ := short hc hb hr he.1
  have hh := mul_le_mul h₁ he.2 (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at hh
  have h := (re_le_norm _).trans hh
  rw [mul_sub,sub_re,show parameterCoord c ^ (2^n)*(27/16*z^2) =
    ((27/16:ℝ):ℂ)*(parameterCoord c ^ (2^n)*z^2) by push_cast;ring,re_ofReal_mul] at h
  linarith

end LeanLibrary.OrbitDirection

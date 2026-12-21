module

public import LeanLibrary.ComplexDynamics.BottomCut.Below

/-! BottomCut — Base. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BottomCut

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

open LeanLibrary.OrbitDirection LeanLibrary.ParameterContinuity

open LeanLibrary.RealCoordinate

open LeanLibrary.SheetArgument LeanLibrary.ParameterInfinity LeanLibrary.ExternalContraction

open LeanLibrary.DyadicOrientation LeanLibrary.PrimaryArc LeanLibrary.PrimaryWake LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.PeriodicSpacing LeanLibrary.MinimumArc
open LeanLibrary.PrimaryComponent LeanLibrary.PrimaryFourRays LeanLibrary.UnitFractionOrbit LeanLibrary.GapParameters

open LeanLibrary.CompanionWake

def base (s : ℝ) : ℂ := s - Real.pi * I

theorem reach_base (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {y : ℂ}, ‖y‖ ≤ B → (OuterBridge.plane n y).im = 0 →
      ∀ s : ℝ, |s| ≤ B → ∀ t ∈ segment ℝ y (base s),
        ‖t‖ ≤ B+Real.pi ∧ t.im < 0 ∧ OuterBridge.plane n t ∉ mandelbrotSet := by
  obtain ⟨δ,hδ,ha⟩ := MirrorLine.strip_avoids (B + Real.pi)
  let d := min δ (Real.pi/2)
  have hd : 0 < d := lt_min hδ (by positivity)
  have hpi : 0 < 2*Real.pi^2 := by positivity
  filter_upwards [ha,SignedTip.uniform_height B (mul_pos hpi hd)] with n hn hm
  intro y hy he s hs t ht
  have hh := hm y hy
  rw [he,mul_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hpi] at hh
  have h : |y.im+Real.pi| < d := lt_of_mul_lt_mul_left hh hpi.le
  have hb : ‖t‖ ≤ B+Real.pi := by
    have hu : ‖base s‖ ≤ B+Real.pi := by
      refine (norm_sub_le _ _).trans ?_
      simpa [abs_of_pos Real.pi_pos] using hs
    apply mem_closedBall_zero_iff.mp
    exact (convex_closedBall (0:ℂ) (B+Real.pi)).segment_subset
      (mem_closedBall_zero_iff.mpr (hy.trans (le_add_of_nonneg_right Real.pi_pos.le)))
      (mem_closedBall_zero_iff.mpr hu) ht
  have hv : |t.im+Real.pi| ≤ d := by
    obtain ⟨a,b,ha',hb',he',rfl⟩ := ht
    rw [add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul,show (base s).im = -Real.pi by simp [base],
        show a*y.im+b*(-Real.pi)+Real.pi = a*(y.im+Real.pi) by linear_combination -Real.pi * he',
        abs_mul,abs_of_nonneg ha']
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h.le
  refine ⟨hb,?_,hn t ((abs_re_le_norm _).trans hb) (hv.trans (min_le_left ..))⟩
  linarith [(abs_le.mp hv).2,show d ≤ Real.pi/2 from min_le_right ..,Real.pi_pos]

end LeanLibrary.BottomCut

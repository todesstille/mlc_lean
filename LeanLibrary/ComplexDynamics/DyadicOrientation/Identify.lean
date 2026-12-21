module

public import LeanLibrary.ComplexDynamics.DyadicOrientation.Landing

/-! DyadicOrientation — Identify. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicOrientation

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

theorem adjacent_upper (B C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P c}, RayWindow.window ⊆ interior K →
      Sheet n B K P → (n:ℝ)^4*dist c (OuterBridge.plane n (P tip)) ≤ C → 0 < c.im := by
  obtain ⟨δ,hδ,ha⟩ := SignedTip.Sheet.arm_height B
  let d := Real.pi^2*δ
  have hd : 0 < d := by unfold d;positivity
  filter_upwards [ha,uniform_height B hd,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/d)),eventually_gt_atTop 0]
    with n hn hm ht hl
  intro K P c hi hp hc
  have hu : targets ⊆ interior K := fun _ h => hi (Or.inr h)
  have he : δ < (P tip).im+Real.pi := hn hu hp _ marked.2.1
  let y := OuterBridge.plane n (P tip)
  have hh : d < (n:ℝ)^3 * y.im := by
    have hs := (abs_lt.mp (hm _ (hp.small _ (interior_subset (hu tip_mem))))).1
    unfold y d
    unfold d at hs
    linarith [mul_lt_mul_of_pos_left he (by positivity : 0 < Real.pi^2)]
  have h₁ : C < (n:ℝ)^4 * y.im := by
    rw [div_lt_iff₀ hd] at ht
    linarith [mul_lt_mul_of_pos_left hh (by positivity : 0 < (n:ℝ))]
  have h₂ : y.im - c.im ≤ dist c y := by
    rw [dist_comm,dist_eq_norm,← sub_im]
    exact (le_abs_self _).trans (abs_im_le_norm _)
  have h₃ : dist c y < y.im :=
    lt_of_mul_lt_mul_left (hc.trans_lt h₁) (by positivity : 0 ≤ (n:ℝ)^4)
  linarith

def firstDirection (n : ℕ) := Complex.exp (-(Real.pi:ℂ)*I / 2^n)

theorem identify_access (B C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P w u}, RayWindow.window ⊆ interior K →
      Sheet n B K P →
      let H := OuterBridge.plane n ∘ P
      Access n H w u → (n:ℝ)^4*dist (H w) (H tip) ≤ C →
      0 < (H w).im ∧ u = firstDirection n := by
  filter_upwards [adjacent_upper B C,first_dyadic B,eventually_gt_atTop 0] with n hn hm hl
  intro K P w u hi hp H ha hc
  have hu : 0 < (H w).im := hn hi hp hc
  refine ⟨hu,?_⟩
  obtain ⟨z,hz,hv,he⟩ := ha.terminal
  rcases hm hi hp hz hv ha.unit ha.depth (LeftRay.height_pos n) he with h|⟨_,h⟩
  · exact h
  have hs := upper_landing ha.unit ha.lands hu
  rw [h] at hs
  exact False.elim ((positive_phase hl).not_ge hs)

end LeanLibrary.DyadicOrientation

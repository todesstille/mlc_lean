module

public import LeanLibrary.ComplexDynamics.RayWindow.Window

/-! RayWindow — Transfer. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayWindow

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

def Accurate (a : ℂ) :=
  ‖param a‖ ≤ 1 ∧ ‖turn a-1‖ ≤ 1/1000 ∧ 9/10 ≤ ‖turn a‖ ∧ ‖turn a‖ ≤ 11/10

theorem accurate_angles (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B → Accurate (angle n t) := by
  have hc : Continuous param := by unfold param cardioidParam turn; fun_prop
  have hh : ∀ᶠ a : ℂ in 𝓝 0, Accurate a := by
    have hu := hc.continuousAt (x := 0)
    have hv := turn_jet.2.2.continuousAt
    filter_upwards [hu.norm.eventually (gt_mem_nhds
        (by norm_num [param,cardioidParam,turn_jet.2.1,show (1:ℂ)/2-1^2/4 = 1/4 by ring,
          norm_div] : ‖param 0‖ < 1)),
      (hv.sub continuousAt_const).norm.eventually (gt_mem_nhds
        (by norm_num [turn_jet.2.1] : ‖turn 0-1‖ < 1/1000))] with a ha hb
    change ‖turn a-1‖ < 1/1000 at hb
    have h₁ := norm_sub_norm_le (turn a) 1
    have h₂ := norm_sub_norm_le (1:ℂ) (turn a)
    rw [norm_one] at h₁
    rw [norm_one,norm_sub_rev] at h₂
    exact ⟨ha.le,hb.le,by linarith,by linarith⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  filter_upwards [angle_small B hr] with n hn
  exact fun _ ht => h (hn _ (mem_closedBall_zero_iff.mpr ht)).1

theorem Accurate.captured (ha : Accurate a) (hv : image a u ∈ LeftRay.region) : u ∈ core := by
  let z := 27/16*u^2+1/2
  obtain ⟨_,hh,h₁,_⟩ := ha
  have hb : ‖z‖ ≤ 72 := by
    have hm : ‖turn a*z‖ ≤ 64 := hv.2
    rw [norm_mul] at hm
    nlinarith [norm_nonneg z]
  have hr : z.re ≤ 72/1000 := by
    have hg := mul_le_mul hh hb (norm_nonneg z) (by norm_num)
    rw [← norm_mul,sub_mul,one_mul] at hg
    have hf := (abs_le.mp ((abs_re_le_norm _).trans hg)).1
    rw [sub_re] at hf
    have hl : (turn a*z).re ≤ 0 := hv.1
    linarith
  constructor
  · have hg := norm_sub_le z (1/2)
    rw [show z-1/2 = 27/16*u^2 by unfold z;ring,norm_mul,norm_div,norm_ofNat,norm_ofNat,
      norm_pow,norm_div,norm_one,norm_ofNat] at hg
    nlinarith [norm_nonneg u]
  · have he : z = ((27/16:ℝ):ℂ)*u^2+((1/2:ℝ):ℂ) := by unfold z;push_cast;rfl
    rw [he,add_re,ofReal_re,re_ofReal_mul] at hr
    linarith

theorem Accurate.large (ha : Accurate a) (hh : 5 < ‖image a u‖) : 2 ≤ ‖u‖^2 := by
  have hg := norm_add_le (27/16*u^2) (1/2)
  rw [norm_mul,norm_div,norm_ofNat,norm_ofNat,norm_pow,norm_div,norm_one,norm_ofNat] at hg
  rw [image,norm_mul] at hh
  have hs := mul_le_mul_of_nonneg_right ha.2.2.2 (norm_nonneg (27/16*u^2+1/2))
  linarith

theorem Accurate.exterior (ha : Accurate a) (hh : 2 ≤ ‖u‖^2) : 2 < ‖image a u‖ := by
  have hl := norm_le_norm_sub_add (27/16*u^2) (-(1/2:ℂ))
  rw [sub_neg_eq_add,norm_mul,norm_div,norm_ofNat,norm_ofNat,norm_pow,norm_neg,
    norm_div,norm_one,norm_ofNat] at hl
  rw [image,norm_mul]
  have hs := mul_le_mul_of_nonneg_right ha.2.2.1 (norm_nonneg (27/16*u^2+1/2))
  linarith

end LeanLibrary.RayWindow

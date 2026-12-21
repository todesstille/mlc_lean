module

public import LeanLibrary.ComplexDynamics.RayLink.Real

/-! RayLink — Side. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayLink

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

def Outside (z : ℂ) := z ∈ RayWindow.window ∧ 2 ≤ ‖z‖^2

theorem side (hz : z ∈ RayWindow.core) (hn : 4 ≤ ‖z‖^2) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ z ∈ S ∧
      (∀ w ∈ S, Outside w) ∧ (S ∩ rim '' rangeR).Nonempty := by
  have hh := hz.2
  rw [sq,mul_re] at hh
  have hm := Complex.sq_norm_sub_sq_re z
  have hy : 2 ≤ z.im^2 := by nlinarith
  have hw : z.im^2 ≤ 49 := by nlinarith [hz.1,norm_nonneg z,sq_nonneg z.re]
  have hv : ∃ t : ℝ, axis t ∈ rim '' rangeR ∧
      ∀ y ∈ uIcc z.im t, 2 ≤ y^2 ∧ y^2 ≤ 49 := by
    have hπ : -(Real.pi/2) ≤ Real.pi/2 := by linarith [Real.pi_pos]
    rcases le_total 0 z.im with h|h
    · refine ⟨2,⟨_,right_mem_Icc.mpr hπ,endpoints.2⟩,?_⟩
      intro y h'
      rcases mem_uIcc.mp h' with h'|h' <;> constructor <;> nlinarith
    · refine ⟨-2,⟨_,left_mem_Icc.mpr hπ,?_⟩,?_⟩
      · rw [endpoints.1,OuterBridge.lower,axis,axis,ofReal_neg,neg_mul]
      intro y h'
      rcases mem_uIcc.mp h' with h'|h' <;> constructor <;> nlinarith
  obtain ⟨t,ht,ht'⟩ := hv
  let f (x : ℝ) := (x:ℂ)+axis z.im
  have hf : Continuous f := by unfold f;fun_prop
  have he : f 0 = axis z.im := by simp [f]
  have he' : f z.re = z := by simp [f,axis]
  let S := f '' uIcc z.re 0
  let T := axis '' uIcc z.im t
  have hc : IsPreconnected (S ∪ T) :=
    IsPreconnected.union (axis z.im) ⟨_,right_mem_uIcc,he⟩ (mem_image_of_mem axis left_mem_uIcc)
      (isPreconnected_uIcc.image _ hf.continuousOn)
      (isPreconnected_uIcc.image _ axis_cont.continuousOn)
  refine ⟨S ∪ T,(isCompact_uIcc.image hf).union (isCompact_uIcc.image axis_cont),hc,
    Or.inl ⟨_,left_mem_uIcc,he'⟩,?_,_,Or.inr (mem_image_of_mem axis right_mem_uIcc),ht⟩
  have hu {w : ℂ} (h : w.re^2 ≤ w.im^2-1/5) (h₁ : 2 ≤ ‖w‖^2) (h₂ : ‖w‖^2 ≤ 49) :
      Outside w := by
    refine ⟨Or.inl (Or.inl ⟨by nlinarith,?_⟩),h₁⟩
    rw [sq,mul_re];nlinarith
  rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
  · have hl : x^2 ≤ z.re^2 := by rcases mem_uIcc.mp hx with h|h <;> nlinarith
    have h := Complex.sq_norm_sub_sq_re (f x)
    apply hu <;> simp only [f,axis,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,
      neg_zero,add_zero,zero_add] at * <;> nlinarith [hz.1,norm_nonneg z,sq_nonneg x]
  · have h := ht' x hx
    have h' := Complex.sq_norm_sub_sq_re (axis x)
    apply hu <;> simp only [axis,ofReal_im,ofReal_re,mul_I_re,mul_I_im,neg_zero] at * <;> nlinarith

end LeanLibrary.RayLink

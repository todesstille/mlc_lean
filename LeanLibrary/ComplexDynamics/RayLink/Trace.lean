module

public import LeanLibrary.ComplexDynamics.RayLink.Side

/-! RayLink — Trace. -/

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

theorem compact_trace (n : ℕ) (hu : ‖u‖ = 1) (hl : ParameterLands u c) :
    IsCompact (Trace n u c) := by
  let f := Function.update (parameterRay u) 0 c
  have hh : ContinuousOn f (Icc 0 (LeftRay.height n)) := by
    intro x hx
    by_cases h : x = 0
    · subst x
      apply continuousWithinAt_update_same.mpr
      exact hl.mono_left (nhdsWithin_mono _ fun y hy => lt_of_le_of_ne hy.1.1
        (fun h => hy.2 (mem_singleton_iff.mpr h.symm)))
    · have hp : x ∈ Ioi (0:ℝ) := lt_of_le_of_ne hx.1 (Ne.symm h)
      have ht := (parameter_ray_continuous hu).continuousAt (isOpen_Ioi.mem_nhds hp)
      apply ContinuousAt.continuousWithinAt
      apply ht.congr
      filter_upwards [eventually_ne_nhds h] with y hy
      exact (Function.update_of_ne hy _ _).symm
  have he : f '' Icc 0 (LeftRay.height n) = Trace n u c := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases h : x = 0
      · exact Or.inl (by simp [f,h])
      exact Or.inr ⟨x,⟨lt_of_le_of_ne hx.1 (Ne.symm h),hx.2⟩,(Function.update_of_ne h _ _).symm⟩
    rintro (rfl|⟨y,hy,rfl⟩)
    · exact ⟨0,left_mem_Icc.mpr (LeftRay.height_pos n).le,Function.update_self ..⟩
    exact ⟨y,⟨hy.1.le,hy.2⟩,Function.update_of_ne hy.1.ne' _ _⟩
  rw [← he]
  exact isCompact_Icc.image_of_continuousOn hh

theorem outer_patch (hz : z ∈ RayWindow.core) (hn : 4 ≤ ‖z‖^2) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ z ∈ S ∧
      (∀ w ∈ S, Outside w) ∧ rim '' rangeR ⊆ S := by
  obtain ⟨S,hc,hs,hz',hh,w,hw,hv⟩ := side hz hn
  have ha : Continuous rim := by unfold rim;fun_prop
  refine ⟨S ∪ rim '' rangeR,hc.union (isCompact_Icc.image ha),
    hs.union w hw hv (isPreconnected_Icc.image _ ha.continuousOn),Or.inl hz',?_,subset_union_right⟩
  rintro _ (h|⟨x,hx,rfl⟩)
  · exact hh _ h
  exact ⟨Or.inr (Or.inr (mem_image_of_mem rim hx)),by rw [norm_rim];norm_num⟩

end LeanLibrary.RayLink

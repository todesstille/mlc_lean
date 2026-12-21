module

public import LeanLibrary.ComplexDynamics.SheetArgument.Lift

/-! SheetArgument — Patch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetArgument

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

theorem patch_norm (hz : z ∈ RayWindow.window) : ‖z‖ ≤ 8 := by
  rcases hz with (h|h)|((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,_,rfl⟩)
  · linarith [h.1]
  · exact h.1
  · simp [axis,abs_of_pos (show 0 < x by linarith [hx.1])]
    linarith [hx.2]
  · simp [OuterBridge.lower,axis,abs_of_pos (show 0 < x by linarith [hx.1])]
    linarith [hx.2]
  rw [norm_rim];norm_num

theorem patch_slit (hz : z ∈ RayWindow.window) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr ((window_mem hz).2.2.2.imp_right And.left)

theorem patch_direction (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P z}, RayWindow.window ⊆ interior K →
      Sheet n B K P → z ∈ RayWindow.core → 4 ≤ ‖z‖^2 →
      let F := parameterCoord ∘ (OuterBridge.plane n ∘ P)
      0 < (F z ^ (2^n) * z^2).re ∧ F z = branch (2^n) F z := by
  filter_upwards [real_on_rim B,OuterBridge.physical B,OrbitDirection.direction B] with n hn hm ht
  intro K P z hi hp hz hl F
  obtain ⟨S,_,hs,hh,ho,hr⟩ := outer_patch hz hl
  have hu : S ⊆ K := fun _ hx => interior_subset (hi (ho _ hx).1)
  let H := OuterBridge.plane n ∘ P
  have hd : ∀ x ∈ S, H x ∈ escapingParameters ∧ 0 < (F x ^ (2^n) * x^2).re :=
    fun x hx => ht hp x (hu hx) (ho x hx).2 (patch_norm (ho x hx).1)
  have hc : ContinuousOn H S := (hm.2.comp hp.continuous
    (fun _ hx => mem_closedBall_zero_iff.mpr (hp.small _ hx))).mono hu
  have hf : ContinuousOn F S := fun x hx =>
    (ParameterContinuity.parameter_continuous (hd _ hx).1).comp_continuousWithinAt (hc x hx)
  obtain ⟨y,hy,hy',hy''⟩ := hn (fun _ h => hi (Or.inr h)) hp
  have hb : 0 ≤ y.re := by
    obtain ⟨t,hx,rfl⟩ := hy
    simpa [rim,Complex.exp_re] using Real.cos_nonneg_of_mem_Icc hx
  refine ⟨(hd _ hh).2,lifted (by positivity) hs hf (fun _ hx => (parameter_maps (hd _ hx).1).2)
    (fun _ hx => patch_slit (ho _ hx).1) (fun _ hx => (hd _ hx).2) (hr hy) hb ?_ hh⟩
  exact positive_coord (hd _ (hr hy)).1 hy' (lt_trans (by norm_num) hy'')

end LeanLibrary.SheetArgument

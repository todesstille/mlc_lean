module

public import LeanLibrary.ComplexDynamics.RayLink.Trace

/-! RayLink — Link. -/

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

theorem real_link (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P w u}, RayWindow.window ⊆ interior K → Sheet n B K P →
      let H := OuterBridge.plane n ∘ P
      Access n H w u → ∃ E : Set ℂ, IsCompact E ∧ IsPreconnected E ∧
        Trace n u (H w) ⊆ E ∧ E ⊆ H '' K ∧ (∀ c ∈ E, c ∈ mandelbrotSet → c = H w) ∧
        ∃ y ∈ E, y.im = 0 ∧ 1/4 < y.re := by
  filter_upwards [real_on_rim B,OuterBridge.physical B,accurate_angles B] with n hn hm hv
  intro K P w u hi hp H ha
  obtain ⟨z,hz,hz',he⟩ := ha.terminal
  obtain ⟨S,hc,hs,hh,ho,hr⟩ := outer_patch hz hz'
  have hu : S ⊆ K := fun _ hx => interior_subset (hi (ho _ hx).1)
  have hf : ContinuousOn H S := (hm.2.comp hp.continuous
    (fun _ hx => mem_closedBall_zero_iff.mpr (hp.small _ hx))).mono hu
  obtain ⟨y,hy,hy',hy''⟩ := hn (fun _ h => hi (Or.inr h)) hp
  have ht := compact_trace n ha.unit ha.lands
  have hx : H z ∈ Trace n u (H w) := Or.inr ⟨_,⟨LeftRay.height_pos n,le_rfl⟩,he.symm⟩
  refine ⟨Trace n u (H w) ∪ H '' S,ht.union (hc.image_of_continuousOn hf),
    (trace_connected n ha.unit ha.lands).union (H z) hx (mem_image_of_mem H hh)
      (hs.image H hf),subset_union_left,union_subset
      (ha.confined.trans (image_mono (fun _ h => interior_subset (hi (Or.inl (Or.inl h))))))
      (image_mono hu),?_,_,Or.inr (mem_image_of_mem H (hr hy)),hy',hy''⟩
  rintro c ((h|⟨t,htt,rfl⟩)|⟨x,hx,rfl⟩) hc'
  · exact h
  · have hh' := (height_membership _).mpr hc'
    rw [parameter_ray_height ha.unit htt.1] at hh'
    exact False.elim (htt.1.ne' hh')
  have hl := (hv _ (hp.small _ (hu hx))).exterior (ho _ hx).2
  rw [← image_eq hp (hu hx)] at hl
  have hd := radius_two hc' ((filled_iter_iff _ _ (n+1)).mpr (mem_mandelbrotSet_iff.mp hc'))
  exact False.elim (hl.not_ge hd)

end LeanLibrary.RayLink

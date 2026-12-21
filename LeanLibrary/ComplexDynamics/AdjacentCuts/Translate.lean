module

public import LeanLibrary.ComplexDynamics.BottomCut.Result

/-! An external continuum between the two adjacent primary limbs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentCuts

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

open LeanLibrary.BottomCut LeanLibrary.TraceBarrier LeanLibrary.WakeBoundary

/-- The target for a short exterior access in an arbitrary phase
coordinate. The indices record observation time and dyadic depth separately. -/
structure Hit (m n : ℕ) (x : ℂ) : Prop where
  companion : Companion (angle m x) n
  side : OuterBridge.plane m x ∈ openWake (firstAngle (n+2)) (2*firstAngle (n+2))
    (cardioidParam (primaryMultiplier (n+2)))
  lands : ParameterLands (DyadicOrientation.firstDirection n) (OuterBridge.plane m x)

structure End (m n : ℕ) (x : ℂ) (V : Set ℂ) (R : ℝ) (s : ℝ) : Prop where
  target : Hit m n x
  compact : IsCompact V
  connected : IsPreconnected V
  start : x ∈ V
  bottom : BottomCut.base s ∈ V
  bounded : ∀ z ∈ V, ‖z‖ ≤ R ∧ z.im < 0
  contact : V ∩ OuterBridge.plane m ⁻¹' mandelbrotSet = {x}

theorem ends :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∃ t V, End n n t V B 0 := by
  obtain ⟨B,hB,h⟩ := one_end
  refine ⟨B+Real.pi,by positivity,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨t,_,hf,hs,hl,hv⟩ := hn
  obtain ⟨V,hk,hc,ht,hb,hh,he,_⟩ := hv 0 (by simpa using hB.le)
  exact ⟨t,V,⟨hf,hs,hl⟩,hk,hc,ht,hb,hh,he⟩

theorem End.shift {m j : ℕ} (h : End m n x V B 0) :
    End (m+j) n (x+j) ((fun y : ℂ => y+j) '' V) (B+j) j := by
  have he (z : ℂ) : angle (m+j) (z+j) = angle m z := by simp [angle]
  have hg (z : ℂ) : OuterBridge.plane (m+j) (z+j) = OuterBridge.plane m z := by
    rw [OuterBridge.plane,he];rfl
  refine ⟨⟨by rw [he];exact h.target.companion,
    by rw [hg];exact h.target.side,by rw [hg];exact h.target.lands⟩,
    h.compact.image (by fun_prop),h.connected.image _ (by fun_prop),
    mem_image_of_mem _ h.start,⟨_,h.bottom,?_⟩,?_,?_⟩
  · simp [BottomCut.base,add_comm,sub_eq_add_neg]
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨(norm_add_le _ _).trans ?_,by simpa using (h.bounded _ hz).2⟩
    rw [Complex.norm_natCast]
    exact add_le_add_left (h.bounded _ hz).1 _
  · refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem_image_of_mem _ h.start,?_⟩)
    · rintro _ ⟨⟨z,hz,rfl⟩,hz'⟩
      rw [mem_preimage,hg] at hz'
      have h' : z ∈ V ∩ OuterBridge.plane m ⁻¹' mandelbrotSet := ⟨hz,hz'⟩
      rw [h.contact,mem_singleton_iff] at h'
      rw [h'];exact mem_singleton _
    rw [mem_preimage,hg]
    exact (show x ∈ V ∩ OuterBridge.plane m ⁻¹' mandelbrotSet by rw [h.contact];simp).2

end LeanLibrary.AdjacentCuts

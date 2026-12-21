module

public import LeanLibrary.ComplexDynamics.AdjacentCuts.Pair

/-! AdjacentCuts — Result. -/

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

/-- The two adjacent limbs meet a common compact continuum at just
their indicated dyadic parameters, one on each limb. Its interior
off these endpoints escapes. -/
theorem separated :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop, ∃ x y V, Pair n x y V R ∧ x ≠ y ∧
      ∀ {α β p r}, WakeData α β p r → r ∈ closure mainCardioid →
        r ≠ cardioidParam (primaryMultiplier (n+4)) →
        r ≠ cardioidParam (primaryMultiplier (n+2)) →
        Disjoint V (OuterBridge.plane (n+3) ⁻¹' closedWake α β r) := by
  obtain ⟨R,hR,h⟩ := pair
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨x,y,V,hv⟩ := hn
  exact ⟨x,y,V,hv,hv.left.distinct hv.right (by omega),fun h => hv.away h⟩

/-- A single crossing in the normalized parameter chart. The
centering point may be anywhere strictly between the two roots. -/
theorem Pair.complete {D L U : Set ℂ} {a : ℂ} (h : Pair n x y V R)
    (ha : a.im = 0) (ha' : |a.re| < 1)
    (hv : Disjoint V D) (hl : IsCompact L) (hr : IsCompact U)
    (hl' : IsPreconnected L) (hr' : IsPreconnected U)
    (hx : x ∈ L) (hy : y ∈ U) (hi : -1 ∈ L) (hj : 1 ∈ U)
    (h₁ : ∀ z ∈ L, ‖z‖ ≤ C ∧ (z = -1 ∨ z.im < 0 ∧ z ∉ D))
    (h₂ : ∀ z ∈ U, ‖z‖ ≤ C ∧ (z = 1 ∨ z.im < 0 ∧ z ∉ D)) :
    ∃ S : Set ℂ, Barrier S a (-1) 1 ∧ S ⊆ closedBall 0 (max R C) ∧
      ∀ z ∈ S, z.im < 0 → z ∉ D := by
  let S := (L ∪ V) ∪ U
  have hh (z) (hz : z ∈ S) :
      ‖z‖ ≤ max R C ∧ (z = -1 ∨ z = 1 ∨ z.im < 0 ∧ z ∉ D) := by
    rcases hz with (hz|hz)|hz
    · obtain ⟨hb,he⟩ := h₁ _ hz
      exact ⟨le_max_of_le_right hb,he.imp_right Or.inr⟩
    · obtain ⟨hb,he⟩ := h.bounded _ hz
      exact ⟨le_max_of_le_left hb,Or.inr (Or.inr ⟨he,Set.disjoint_left.mp hv hz⟩)⟩
    exact ⟨le_max_of_le_right (h₂ z hz).1,Or.inr (h₂ z hz).2⟩
  refine ⟨S,⟨(hl.union h.compact).union hr,
    IsPreconnected.union y (Or.inr h.last) hy (hl'.union x hx h.first h.connected) hr',
    Or.inl (Or.inl hi),Or.inr hj,by simp [ha],by simp [ha],by simpa using (abs_lt.mp ha').1,
    by simpa using (abs_lt.mp ha').2,?_,?_⟩,fun _ hz => mem_closedBall_zero_iff.mpr (hh _ hz).1,?_⟩
  · intro z hz
    rcases (hh z hz).2 with rfl|rfl|hs
    · simp [ha]
    · simp [ha]
    exact hs.1.le.trans_eq ha.symm
  · intro hz
    rcases (hh a hz).2 with rfl|rfl|hs
    · simp at ha'
    · simp at ha'
    exact hs.1.ne ha
  intro z hz hn
  rcases (hh z hz).2 with rfl|rfl|hs
  · simp at hn
  · simp at hn
  exact hs.2

end LeanLibrary.AdjacentCuts

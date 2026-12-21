module

public import LeanLibrary.ComplexDynamics.BottomCut.Base

/-! BottomCut — Result. -/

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

/-- In the phase variable, the marked point connects to any prescribed
point of the common escaping strip in a bounded window. -/
theorem one_end :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∃ t : ℂ, ‖t‖ ≤ B ∧
      let F := OuterBridge.plane n
      let b := primaryMultiplier (n+2)
      Companion (angle n t) n ∧
      F t ∈ WakeBoundary.openWake (firstAngle (n+2)) (2*firstAngle (n+2)) (cardioidParam b) ∧
      ParameterLands (DyadicOrientation.firstDirection n) (F t) ∧
      ∀ s : ℝ, |s| ≤ B → ∃ V : Set ℂ, IsCompact V ∧ IsPreconnected V ∧
        t ∈ V ∧ base s ∈ V ∧ (∀ x ∈ V, ‖x‖ ≤ B+Real.pi ∧ x.im < 0) ∧
        V ∩ F ⁻¹' mandelbrotSet = {t} ∧
        ∀ {α β p r}, WakeData α β p r → r ∈ closure mainCardioid → r ≠ cardioidParam b →
          Disjoint V (F ⁻¹' closedWake α β r) := by
  obtain ⟨B,hB,_,_,_,_,h⟩ := labelled_link
  refine ⟨B,hB,?_⟩
  filter_upwards [h,physical B,reach_base B] with n hn hm hr
  obtain ⟨K,P,w,E,hp,_,hw,_,ha,hf,_,_,_,hk,hl,_,hv,he,⟨y,hy,hy',_⟩,_,ht,hsep⟩ := hn
  let F := OuterBridge.plane n
  let t := P w
  have hh : F t ∈ E ∩ mandelbrotSet := he.symm ▸ (mem_singleton _)
  have hu : E ⊆ F '' closedBall 0 B := by
    intro x hx
    obtain ⟨v,hv',rfl⟩ := hv hx
    exact ⟨P v,mem_closedBall_zero_iff.mpr (hp.small _ hv'),rfl⟩
  obtain ⟨S,hS,hc,hs,hh'⟩ := pull_patch (isCompact_closedBall _ _) hm.1 hm.2 hk hl hu
  have h₀ : t ∈ closedBall (0:ℂ) B := mem_closedBall_zero_iff.mpr (hp.small _ hw)
  have h₁ : t ∈ S := by
    obtain ⟨x,hx,hx'⟩ := (show F t ∈ F '' S by rw [hh'];exact hh.1)
    exact hm.1 (hS hx) h₀ hx' ▸ hx
  have h₂ : ∀ x ∈ S, F x ∈ E := fun x hx => hh' ▸ mem_image_of_mem F hx
  have h₃ := ht (Or.inl (mem_singleton _))
  refine ⟨t,hp.small _ hw,hf,h₃,ha.lands,?_⟩
  intro s hsb
  obtain ⟨z,hz,hz'⟩ := (show y ∈ F '' S by rw [hh'];exact hy)
  have hb := hr (mem_closedBall_zero_iff.mp (hS hz)) ((congrArg Complex.im hz').trans hy') s hsb
  let V := S ∪ segment ℝ z (base s)
  have he' : V ∩ F ⁻¹' mandelbrotSet = {t} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inl h₁,hh.2⟩)
    rintro x ⟨hx|hx,hx'⟩
    · have h' : F x ∈ E ∩ mandelbrotSet := ⟨h₂ _ hx,hx'⟩
      rw [he,mem_singleton_iff] at h'
      exact mem_singleton_iff.mpr (hm.1 (hS hx) h₀ h')
    exact False.elim ((hb _ hx).2.2 hx')
  refine ⟨V,hc.union (StripCuts.compact_join _ _),hs.union z hz (left_mem_segment ..)
    (convex_segment ..).isPreconnected,Or.inl h₁,Or.inr (right_mem_segment ..),?_,he',?_⟩
  · rintro x (hx|hx)
    · exact ⟨(mem_closedBall_zero_iff.mp (hS hx)).trans (le_add_of_nonneg_right Real.pi_pos.le),
        below (data (by omega)) h₃ he (h₂ x hx)⟩
    exact ⟨(hb _ hx).1,(hb _ hx).2.1⟩
  intro α β p r hd hc' hn'
  refine Set.disjoint_left.mpr ?_
  rintro x (hx|hx) h'
  · exact Set.disjoint_left.mp (hsep hd hc' hn') (h₂ _ hx) h'
  exact (hb _ hx).2.2 h'.1

end LeanLibrary.BottomCut

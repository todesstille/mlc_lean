module

public import LeanLibrary.ComplexDynamics.RayWindow.Connected

/-! RayWindow — Result. -/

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

theorem in_region (hu : ‖u‖ = 1) (hl : ParameterLands u c)
    (he : squareIter n u = -1) (hx : x ∈ Trace n u c) :
    (quadraticMap x)^[n+1] 0 ∈ LeftRay.region := by
  rcases hx with rfl|⟨t,ht,rfl⟩
  · have hc (j : ℕ) : Continuous (fun z : ℂ => (quadraticMap z)^[j] 0) := by
      induction j with
      | zero => exact continuous_const
      | succ j ih =>
        simp only [iterate_succ_apply',quadraticMap] at *
        fun_prop
    have hh : IsClosed LeftRay.region := by
      change IsClosed ({v : ℂ | v.re ≤ 0} ∩ {v : ℂ | ‖v‖ ≤ 64})
      exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    apply hh.mem_of_tendsto ((hc (n+1)).continuousAt.tendsto.comp hl)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (LeftRay.height_pos n))] with x hx hx'
    exact image_region hu he hx hx' rfl
  · exact image_region hu he ht.1 ht.2 rfl

/-- An entire dyadic approach is forced to stay in the marked chart.
No choice of numerator or unproved control on radial lengths is used. -/
theorem ray_capture (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P}, IsCompact K → window ⊆ interior K → Sheet n B K P →
      ∀ {u c}, ‖u‖ = 1 → squareIter n u = -1 → ParameterLands u c →
      let H := OuterBridge.plane n ∘ P
      c ∈ H '' K → Trace n u c ⊆ H '' core ∧
        ∃ z ∈ core, 2 ≤ ‖z‖^2 ∧ H z = parameterRay u (LeftRay.height n) := by
  filter_upwards [accurate_angles B,OuterBridge.physical B,angle_small B one_pos] with n hn hm hv
  intro K P hk hi hP u c hu he hl H hc
  have hf : core ⊆ interior K := fun _ hz => hi (Or.inl (Or.inl hz))
  have hs : MapsTo P K (closedBall 0 B) := fun _ hz =>
    mem_closedBall_zero_iff.mpr (hP.small _ hz)
  have ha : AnalyticOnNhd ℂ H (interior K) := by
    intro z hz
    have hh : AnalyticAt ℂ param (angle n (P z)) := by
      have ht := turn_jet.1 (angle n (P z)) (mem_univ _)
      unfold param cardioidParam
      fun_prop
    exact (hh.comp (hv _ (hs (interior_subset hz))).2).comp (hP.regular _ hz)
  have hj : Trace n u c ⊆ H '' core := by
    apply covered hk (hm.1.comp hP.injective hs) (hm.2.comp hP.continuous hs) ha
      (trace_connected n hu hl) ⟨c,Or.inl rfl,hc⟩ _ hf
    intro w hw hh
    apply (hn _ (hP.small w hw)).captured
    rw [← image_eq hP hw]
    exact in_region hu hl he hh
  refine ⟨hj,?_⟩
  obtain ⟨z,hz,hz'⟩ := hj (show parameterRay u (LeftRay.height n) ∈ Trace n u c from
    Or.inr (mem_image_of_mem _ ⟨LeftRay.height_pos n,le_rfl⟩))
  have hv' := interior_subset (hf hz)
  have ht := hn _ (hP.small z hv')
  refine ⟨z,hz,ht.large ?_,hz'⟩
  rw [← image_eq hP hv']
  exact target_large hu he hz'.symm ht.1

end LeanLibrary.RayWindow

module

public import LeanLibrary.ComplexDynamics.DyadicTrace.Terminal

/-! DyadicTrace — Label. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicTrace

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

def tip := axis tipMark

theorem tip_mem : tip ∈ targets := Or.inl (Or.inl (mem_image_of_mem axis marked.2.1))

theorem tip_pos : 0 < ‖tip‖ := norm_pos_iff.mpr (axis_mem marked.2.1).1

/-- On every selected chart with room for the window there is a
companion point close to the alpha landing, with a genuine external ray. -/
theorem labelled (hB : 0 < B) (hi : RayWindow.window ⊆ interior K) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P}, Sheet n B K P →
      ∃ w ∈ K, ∃ u : ℂ, ‖u‖ = 1 ∧ squareIter n u = -1 ∧
        let H := OuterBridge.plane n ∘ P
        ParameterLands u (H w) ∧ landsAt (H w) u (H w) ∧
        Companion (angle n (P w)) n ∧ Landing (angle n (P tip)) n ∧
        c ≤ (n:ℝ)^4*dist (H w) (H tip) ∧ (n:ℝ)^4*dist (H w) (H tip) ≤ C := by
  have ht : targets ⊆ interior K := fun _ hz => hi (Or.inr hz)
  obtain ⟨s,hs,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds (ht tip_mem))
  let r := min (s/2) ‖tip‖
  have hr : 0 < r := lt_min (half_pos hs) tip_pos
  have hm : closedBall tip (2*r) ⊆ interior K :=
    (closedBall_subset_closedBall (by linarith [show r ≤ s/2 from min_le_left ..])).trans hh
  obtain ⟨c,hc,C,hC,hl⟩ := Sheet.local_scale hB hr (min_le_right ..) hm
  obtain ⟨δ,hδ,ha⟩ := SignedTip.Sheet.arm_height B
  have hu := tip_pos
  refine ⟨c*(‖tip‖/4),by positivity,C*(10*‖tip‖),by positivity,?_⟩
  filter_upwards [hl,Sheet.companion hB hr hm,half_turn_size B,ha,upper_sign B (half_pos hδ),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (B/r*(10*‖tip‖)/(δ/2)))] with n hb hv hh' ha' hs' hn
  intro P hp
  obtain ⟨w,hw,he,h₁,h₂⟩ := hv hp
  have hw' : w ∈ K := interior_subset (hm (closedBall_subset_closedBall (by linarith) hw))
  have hi' := hh' _ (hp.small w hw')
  have hf := companion_landing (n := n) hi'.2.2.2
    ((hp.hits w hw').trans (congrArg (fun z : ℂ => z^2) he))
  have hn' := hi'.2.2.1
  have h₀ : dist (P w) (P tip) < δ/2 := by
    have hg := hp.slope hr hm hw (mem_closedBall_self hr.le)
    rw [div_lt_iff₀ (half_pos hδ)] at hn
    apply lt_of_mul_lt_mul_left _ hn'.le
    linarith only [hn,mul_le_mul_of_nonneg_left h₂ (div_pos hB hr).le,
      mul_le_mul_of_nonneg_left hg hn'.le]
  have hi'' := (abs_im_le_norm (P w-P tip)).trans_lt (by rwa [dist_eq_norm] at h₀)
  rw [sub_im] at hi''
  have hg : δ < (P tip).im+Real.pi := ha' ht hp _ marked.2.1
  obtain ⟨h₅,h₆⟩ := hs' _ (hp.small w hw') (by linarith [(abs_lt.mp hi'').1])
  obtain ⟨u,hu',hd,ht',hz,hy⟩ := dyadic_label hf h₅ h₆
  rw [square_succ] at hz
  have hw'' := (sq_eq_one_iff.mp hz).resolve_left (hy n le_rfl)
  refine ⟨w,hw',u,hu',hw'',ht',hd,hf,landing ((hp.hits tip (interior_subset (ht tip_mem))).trans
    marks_sq.2.1),?_⟩
  obtain ⟨h₃,h₄⟩ := hb hp w hw
  simp only [comp_apply]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₃ hn'.le,mul_le_mul_of_nonneg_left h₁ hc.le]
  · linarith only [mul_le_mul_of_nonneg_left h₄ hn'.le,mul_le_mul_of_nonneg_left h₂ hC.le]

end LeanLibrary.DyadicTrace

module

public import LeanLibrary.ComplexDynamics.CompanionTip.Landing

/-! CompanionTip — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompanionTip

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

/-- Two distinct parameters at distance comparable to N⁻⁴ on the same
marked sheet. Both critical points land after exactly N+2 iterates,
one at each of the two algebraic choices of fixed point. -/
theorem paired_tips :
    ∃ B > 0, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ K : Set ℂ, targets ⊆ interior K ∧ K ⊆ X ∧
    ∀ᶠ n : ℕ in atTop, ∃ P w, Sheet n B K P ∧ w ∈ K ∧
      w = turn (-angle n (P w)/2)*axis tipMark ∧
      Landing (angle n (P (axis tipMark))) n ∧ Companion (angle n (P w)) n ∧
      let d := dist (OuterBridge.plane n (P w)) (OuterBridge.plane n (P (axis tipMark)))
      c ≤ (n:ℝ)^4*d ∧ (n:ℝ)^4*d ≤ C := by
  let u := axis tipMark
  have hu : 0 < ‖u‖ := by
    unfold u axis tipMark
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),norm_I]
    positivity
  obtain ⟨K,hK,hi,hx⟩ := exists_compact_between OuterBridge.compact open_X targets_mem
  have ht : u ∈ interior K := hi (Or.inl (Or.inl (mem_image_of_mem axis marked.2.1)))
  obtain ⟨s,hs,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds ht)
  let r := min (s/2) ‖u‖
  have hr : 0 < r := lt_min (half_pos hs) hu
  have hm : closedBall u (2*r) ⊆ interior K :=
    (closedBall_subset_closedBall (by linarith [show r ≤ s/2 from min_le_left ..])).trans hh
  obtain ⟨B,hB,h⟩ := sheets hK hx
    (interior_subset (hi (Or.inl (Or.inl (mem_image_of_mem axis marked.1)))))
  obtain ⟨c,hc,C,hC,hl⟩ := Sheet.local_scale hB hr (min_le_right ..) hm
  refine ⟨B,hB,c*(‖u‖/4),by positivity,C*(10*‖u‖),by positivity,K,hi,hx,?_⟩
  filter_upwards [h,hl,Sheet.companion hB hr hm,half_turn_size B] with n hn hb hv hh'
  obtain ⟨P,hP⟩ := hn
  obtain ⟨w,hw,he,h₁,h₂⟩ := hv hP
  have hw' : w ∈ K := interior_subset (hm (closedBall_subset_closedBall (by linarith) hw))
  have hi' : turn (angle n (P w)) ≠ 2 := (hh' _ (hP.small _ hw')).2.2.2
  refine ⟨P,w,hP,hw',he,landing ((hP.hits _ (interior_subset ht)).trans marks_sq.2.1),
    companion_landing hi' ((hP.hits w hw').trans (congrArg (fun z : ℂ => z^2) he)),?_⟩
  obtain ⟨h₃,h₄⟩ := hb hP w hw
  change c * (‖u‖/4) ≤ (n:ℝ)^4 * dist (OuterBridge.plane n (P w)) (OuterBridge.plane n (P u)) ∧
    (n:ℝ)^4 * dist (OuterBridge.plane n (P w)) (OuterBridge.plane n (P u)) ≤ C * (10*‖u‖)
  constructor
  · have hh := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hh,mul_le_mul_of_nonneg_left h₁ hc.le]
  · have hh := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hh,mul_le_mul_of_nonneg_left h₂ hC.le]

end LeanLibrary.CompanionTip

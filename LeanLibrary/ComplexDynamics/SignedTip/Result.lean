module

public import LeanLibrary.ComplexDynamics.SignedTip.Dyadic
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Result

/-! SignedTip — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedTip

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

/-- Both markings are on the upper side. The companion is the endpoint
of a parameter ray with exact dyadic depth N+1. -/
theorem signed_pair :
    ∃ B > 0, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ K : Set ℂ, targets ⊆ interior K ∧ K ⊆ X ∧
    ∀ᶠ n : ℕ in atTop, ∃ P w, Sheet n B K P ∧ w ∈ K ∧
      w = turn (-angle n (P w)/2)*axis tipMark ∧
      let a := angle n (P (axis tipMark))
      let b := angle n (P w)
      let d := dist (param b) (param a)
      c ≤ (n:ℝ)^4*d ∧ (n:ℝ)^4*d ≤ C ∧
      Landing a n ∧ Companion b n ∧
      0 < (param a).im ∧ 0 < (param b).im ∧
      alphaPoint (param a) = turn a/2 ∧ betaPoint (param b) = 1-turn b/2 ∧
      ∃ u, ‖u‖ = 1 ∧ landsAt (param b) u (param b) ∧ ParameterLands u (param b) ∧
        squareIter (n+1) u = 1 ∧ ∀ j ≤ n, squareIter j u ≠ 1 := by
  obtain ⟨B,hB,c,hc,C,hC,K,hi,hx,h⟩ := paired_tips
  obtain ⟨δ,hδ,hh⟩ := Sheet.arm_height B
  refine ⟨B,hB,c,hc,C,hC,K,hi,hx,?_⟩
  filter_upwards [h,hh,upper_sign B (half_pos hδ),MeridianArc.scale B,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/(δ/2)))]
    with n hn hm hu hs hp
  obtain ⟨P,w,hP,hw,he,ha,hb,h₁,h₂⟩ := hn
  let v := axis tipMark
  have ht := hP.small v (interior_subset (hi (Or.inl (Or.inl (mem_image_of_mem axis marked.2.1)))))
  have hv : δ < (P v).im+Real.pi := hm hi hP _ marked.2.1
  obtain ⟨ha',ha''⟩ := hu (P v) ht ((half_lt_self hδ).trans hv).le
  have hl : dist (P w) (P v) < δ/2 := by
    have hg := (hs _ _ (hP.small w hw) ht).1
    have hn' : 0 < (n:ℝ) := (div_pos hC (half_pos hδ)).trans hp
    rw [div_lt_iff₀ (half_pos hδ)] at hp
    apply lt_of_mul_lt_mul_left _ hn'.le
    apply lt_of_le_of_lt _ hp
    apply le_trans _ h₂
    have hg' := mul_le_mul_of_nonneg_left hg hn'.le
    change (n:ℝ)*dist (P w) (P v) ≤ (n:ℝ)^4*dist (OuterBridge.plane n (P w)) (OuterBridge.plane n (P v))
    linarith only [hg',mul_nonneg hn'.le (dist_nonneg (x := P w) (y := P v))]
  have hf := (abs_im_le_norm (P w-P v)).trans_lt (by rwa [dist_eq_norm] at hl)
  rw [sub_im] at hf
  obtain ⟨hb',hb''⟩ := hu (P w) (hP.small w hw) (by linarith [(abs_lt.mp hf).1])
  exact ⟨P,w,hP,hw,he,h₁,h₂,ha,hb,ha',hb',(canonical ha.1 ha' ha'').2,
    (canonical hb.1 hb' hb'').1,dyadic_label hb hb' hb''⟩

end LeanLibrary.SignedTip

module

public import LeanLibrary.ComplexDynamics.SignedTip.Height
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Result

/-! SignedTip — Labels. -/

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

theorem canonical (hc : param a ∈ mandelbrotSet) (hi : 0 < (param a).im)
    (ht : 0 < (turn a).im) :
    betaPoint (param a) = 1-turn a/2 ∧ alphaPoint (param a) = turn a/2 := by
  obtain ⟨b,hb,hf,hb',_⟩ := zero_landing hc hi (chosen_chart hc)
  have he : betaPoint (param a) = b := tendsto_nhds_unique (beta_lands hc).1 hb
  have ha : b ≠ turn a/2 := by
    intro hx
    rw [hx] at hb'
    norm_num [div_eq_mul_inv,mul_im] at hb'
    linarith
  have h : (b-turn a/2)*(b-(1-turn a/2)) = 0 := by
    unfold quadraticMap param cardioidParam at hf
    linear_combination hf
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha))
  rw [alphaPoint,he,h']
  exact ⟨rfl,by ring⟩

theorem Sheet.arm_height (B : ℝ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ {K P}, targets ⊆ interior K → Sheet n B K P →
      ∀ x ∈ interval, δ < (P (axis x)).im+Real.pi := by
  obtain ⟨δ,hδ,hh⟩ := negative_gap B
  obtain ⟨_,_,_,_,_,_,he⟩ := center_identification
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh,he] with n hn hm
  intro K P hi hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,_⟩ := hm
  obtain ⟨t,⟨ht,hv⟩,_⟩ := hx
  rw [hp.selects t ht hv] at ht
  have hu : MapsTo axis interval K :=
    fun _ hy => interior_subset (hi (Or.inl (Or.inl (mem_image_of_mem axis hy))))
  let f (x : ℝ) := (P (axis x)).im+Real.pi
  have hc : ContinuousOn f interval :=
    (Complex.continuous_im.comp_continuousOn (hp.continuous.comp axis_cont.continuousOn hu)).add
      continuousOn_const
  have hd (x) (hx : x ∈ interval) : δ < |f x| := by
    apply hn _ (hp.small _ (hu hx))
    rw [hp.hits _ (hu hx),axis_square,← ofReal_pow,neg_re,ofReal_re]
    exact neg_nonpos.mpr (sq_nonneg _)
  intro x hx
  have hf : 0 < f x := by
    by_contra! h
    have hm' : 0 < f centerMark := lt_trans (by norm_num) (HeightBarrier.margin ht)
    obtain ⟨y,hy,hy'⟩ := (show IsPreconnected interval from isPreconnected_Icc).intermediate_value
      hx marked.1 hc (show 0 ∈ Icc (f x) (f centerMark) from ⟨h,hm'.le⟩)
    have h' := hd y hy
    rw [hy',abs_zero] at h'
    exact hδ.not_ge h'.le
  exact (hd x hx).trans_eq (abs_of_pos hf)

end LeanLibrary.SignedTip

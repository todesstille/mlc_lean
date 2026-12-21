module

public import LeanLibrary.ComplexDynamics.RayLink.Continue

/-! RayLink — Real. -/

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

theorem real_on_rim (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P}, targets ⊆ interior K → Sheet n B K P →
      ∃ z ∈ rim '' rangeR, (OuterBridge.plane n (P z)).im = 0 ∧
        1/4 < (OuterBridge.plane n (P z)).re := by
  obtain ⟨_,_,_,_,_,_,he⟩ := center_identification
  obtain ⟨δ,hδ,hh⟩ := negative_gap B
  filter_upwards [he,hh,uniform_height B (show 0 < 2*Real.pi^2*δ by positivity),
    angle_small B (by norm_num : (0:ℝ) < 1/10),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B),eventually_gt_atTop 0]
    with n hn hm hu ha hN hnpos
  intro K P hi hp
  obtain ⟨Q,D,g,hQ,_,hc,hj,hd,hgq,_,hx,_⟩ := hn
  obtain ⟨t,⟨ht,hv⟩,ht'⟩ := hx
  have hh : P (axis centerMark) = Q (axis centerMark) := by
    have hu : axis centerMark ∈ targets := Or.inl (Or.inl (mem_image_of_mem axis marked.1))
    have hg : ‖Q (axis centerMark)+1‖ ≤ 1/Real.pi := by
      rw [hgq];exact center_phase hnpos hd.attachment hd.inside
    exact (hp.selects t ht hv).symm.trans (ht' _ ⟨hg,(hQ.equation _ hu).trans marks_sq.1⟩).symm
  have heq := continued hi hp hQ.continuous hQ.equation hh
  obtain ⟨z,hz,hr⟩ := crosses hc hj
  rw [comp_apply,← heq hz] at hr
  have hb := hp.small z (interior_subset (hi hz))
  have hl := meridian (OuterBridge.upper hN hb
    (mem_ball_zero_iff.mp (ha _ (mem_closedBall_zero_iff.mpr hb)).1)).1 hr
  refine ⟨z,?_,hr,hl⟩
  rcases hz with h|h
  · have hn' : (picture n (P z)).re ≤ 0 := by
      rw [hp.hits z (interior_subset (hi (Or.inl h)))]
      rcases h with ⟨x,_,rfl⟩ | ⟨x,_,rfl⟩ <;>
        simp only [OuterBridge.lower,neg_sq,axis_square,← ofReal_pow,neg_re,ofReal_re] <;>
        exact neg_nonpos.mpr (sq_nonneg _)
    have h₁ := hm _ hb hn'
    have h₂ := hu _ hb
    rw [hr,mul_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi^2)] at h₂
    exact False.elim ((mul_lt_mul_of_pos_left h₁ (by positivity : 0 < 2*Real.pi^2)).not_ge h₂.le)
  exact h

end LeanLibrary.RayLink

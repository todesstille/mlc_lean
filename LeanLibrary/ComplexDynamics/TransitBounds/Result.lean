module

public import LeanLibrary.ComplexDynamics.TransitBounds.Clock

/-! TransitBounds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.MeridianArc LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

variable {L : Ultrafilter ℕ} {d : ℕ → ℕ}

theorem profile_accuracy :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : Ultrafilter ℕ} {d : ℕ → ℕ},
      Tendsto d (L : Filter ℕ) atTop → ∀ t : ℂ, t.re ≤ -C →
      profile L d t ≠ 0 ∧ ‖reciprocal Qzero (profile L d t) - t‖ ≤ C + ‖t‖/10^6 := by
  obtain ⟨C,hC,h⟩ := CriticalShot.phase_estimate
  refine ⟨2*C,hC.trans (by linarith),?_⟩
  intro L d hd t ht
  have hh := turn_jet.2.2.continuousAt.tendsto.comp ((angle_zero t).comp hd)
  rw [turn_jet.2.1] at hh
  have hl := (profile_limit hd t).div hh one_ne_zero
  rw [div_one] at hl
  have hm : Tendsto (fun j => orbit Qzero (angle (d j) t) (d j)) (L : Filter ℕ)
      (𝓝 (profile L d t)) := by
    refine hl.congr' (Eventually.of_forall fun j => ?_)
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  have he (N : ℕ) (hn : ‖shot Qzero N t - t‖ ≤ C+‖t‖/10^6) :
      ‖-1 - coeff Qzero * orbit Qzero (angle N t) N * t‖ ≤
        ‖coeff Qzero * orbit Qzero (angle N t) N‖*(C+‖t‖/10^6) := by
    let x := coeff Qzero * orbit Qzero (angle N t) N
    have hu : x ≠ 0 := by
      intro hx
      change ‖-x⁻¹ - t‖ ≤ _ at hn
      rw [hx,inv_zero,neg_zero,zero_sub,norm_neg] at hn
      linarith [(abs_le.mp (abs_re_le_norm t)).1]
    have hv : -1 - x*t = x*(shot Qzero N t-t) := by
      change -1 - x*t = x*(-x⁻¹-t)
      rw [mul_sub,mul_neg,mul_inv_cancel₀ hu]
    change ‖-1-x*t‖ ≤ _
    rw [hv,norm_mul]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have hb := hm.const_mul (coeff Qzero)
  have hc := le_of_tendsto_of_tendsto
    (((hb.mul_const t).const_sub (-1)).norm)
    (hb.norm.mul_const (C+‖t‖/10^6)) ((hd.eventually (h ‖t‖)).mono
      fun _ hh' => he _ (hh' Qzero (Or.inl rfl) t (by linarith) le_rfl).2.2)
  have hv : profile L d t ≠ 0 := by
    intro hz
    simp [hz] at hc;linarith
  refine ⟨hv,?_⟩
  have hn := mul_ne_zero (coeff_ne (show Qzero ∈ baseClass from Or.inl rfl)) hv
  rw [reciprocal,← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn),← norm_mul,mul_sub,mul_neg,
    mul_inv_cancel₀ hn]
  exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))

end LeanLibrary.TransitBounds

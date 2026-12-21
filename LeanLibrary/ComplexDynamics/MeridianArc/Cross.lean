module

public import LeanLibrary.ComplexDynamics.MeridianArc.Scale

/-! MeridianArc — Cross. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MeridianArc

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
open LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem real_escape {c : ℂ} (ha : 1/4 < c.re) (he : c.im = 0) : c ∉ mandelbrotSet := by
  intro hc
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(c.re-1/4))
  rw [div_lt_iff₀ (by linarith)] at hN
  have hh (n : ℕ) : ((quadraticMap c)^[n] 0).im = 0 ∧
      (n:ℝ)*(c.re-1/4) ≤ ((quadraticMap c)^[n] 0).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',quadraticMap,pow_two,add_im,mul_im,add_re,mul_re,ih.1,
        he,Nat.cast_succ]
      exact ⟨by ring,by nlinarith [sq_nonneg (((quadraticMap c)^[n] 0).re - 1/2),ih.2]⟩
  have hn := radius_two hc ((filled_iter_iff c 0 N).mpr (mem_mandelbrotSet_iff.mp hc))
  linarith [(hh N).2,re_le_norm ((quadraticMap c)^[N] 0)]

theorem crosses {H : ℂ → ℂ} (hc : ContinuousOn H targets)
    (he : H (OuterBridge.lower centerMark) = conj (H (axis centerMark))) :
    ∃ x ∈ targets, (H x).im = 0 := by
  have ht := TransitArcs.marked.1
  have hu : axis centerMark ∈ targets := Or.inl (Or.inl (mem_image_of_mem axis ht))
  have hv : OuterBridge.lower centerMark ∈ targets := Or.inl
    (Or.inr (mem_image_of_mem OuterBridge.lower ht))
  have hf : ContinuousOn (fun u => (H u).im) targets := continuous_im.comp_continuousOn hc
  have hp := OuterBridge.connected.isPreconnected
  rcases le_total (H (axis centerMark)).im 0 with h|h
  · exact hp.intermediate_value hu hv hf
      (show 0 ∈ Icc _ _ from ⟨h,by rw [he,conj_im];linarith⟩)
  exact hp.intermediate_value hv hu hf
    (show 0 ∈ Icc _ _ from ⟨by rw [he,conj_im];linarith,h⟩)

end LeanLibrary.MeridianArc

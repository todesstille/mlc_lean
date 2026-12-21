module

public import LeanLibrary.ComplexDynamics.HolomorphicCollar.Bound

/-! Near zero the central panel must be high, with uniform height cutoff. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HolomorphicCollar

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
open LeanLibrary.MarkedAtlas LeanLibrary.MovingMark
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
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

variable {F G h₀ : ℂ → ℂ → ℂ} {A y₀ : ℂ → ℂ} {p q : ℂ} {D₀ r₀ R₀ η : ℝ}
variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

theorem panel_norm (hs : Sign s) (hw : w ∈ CubicLog.strip) (i : Label) :
    ‖model (panel s i w)‖ = ‖criticalValue‖ * Real.exp (-(2*Real.pi)*(s.re*w.im)) := by
  rw [panel_model hs i hw,mark_square hs,norm_mul,cylinder,CylinderProjection.factor,norm_exp]
  congr 2
  rcases hs with rfl|rfl <;> simp [kappa]

theorem high (hs : Sign s) (H : ℝ) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, ∃ w ∈ CubicLog.strip,
      H+1 < s.re*w.im ∧ panel s .a w ∈ collar ∧ panel s .a w = L z := by
  have ha := (model_deriv (L 0)).1.comp (f := L) (chart_analytic _ (mem_ball_self zero_lt_one))
  have hv : ‖(model ∘ L) 0‖ < ‖criticalValue‖ * Real.exp (-(2*Real.pi)*max (H+1) 13) := by
    have hc : criticalValue ≠ 0 := by norm_num [criticalValue]
    rw [comp_apply,show L 0 = 0 by simp [L],show model 0 = 0 by simp [model],norm_zero]
    exact mul_pos (norm_pos_iff.mpr hc) (Real.exp_pos _)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 0.999)),
    (ha.continuousAt.norm.eventually (gt_mem_nhds hv)).filter_mono nhdsWithin_le_nhds]
    with z hn hz he
  have hz' : L z ∈ collar := mem_image_of_mem L hz
  have hn' : L z ≠ 0 := by
    intro h
    exact hn (chart_inj (ball_subset_ball (by norm_num : (0.999:ℝ) ≤ 1) hz)
      (mem_ball_self zero_lt_one) (by simpa [L] using h))
  obtain ⟨i,w,hw,hi⟩ := ModelCollar.covered hs hz' hn'
  change ‖model (L z)‖ < _ at he
  rw [← hi,panel_norm hs hw.1] at he
  have hh := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left he (norm_nonneg _))
  have hhi : max (H+1) 13 < s.re*w.im := by
    by_contra! h
    exact hh.not_ge (mul_le_mul_of_nonpos_left h (by linarith [Real.pi_pos]))
  have h₀ : i = .a := hw.2.2.resolve_left (by linarith [le_max_right (H+1) 13])
  subst i
  exact ⟨w,hw.1,(le_max_left ..).trans_lt hhi,hi.symm ▸ hz',hi⟩

theorem evaluations (ho : IsOpen S) (hd : ∀ p ∈ S, ParabolicReturn.Normalized (F p))
    (hs : Sign s) (H : ℝ)
    (ht : ∀ w ∈ CubicLog.strip, H+1 < s.re*w.im → panel s .a w ∈ collar →
      AnalyticOnNhd ℂ (fun p => F p (panel s .a w)) S) :
    ∀ z ∈ collar, AnalyticOnNhd ℂ (fun p => F p z) S := by
  have hf : ∃ᶠ u in 𝓝[≠] 0, tested (fun p => F p ∘ L) S u := by
    apply (high hs H).frequently.mono
    rintro u ⟨w,hw,hh,hc,he⟩
    have hu := ht w hw hh hc
    rw [he] at hu
    exact hu
  rintro _ ⟨z,hz,rfl⟩
  exact propagate (F := fun p => F p ∘ L) ho (convex_ball (0:ℂ) 0.999).isPreconnected (fun _ hz => bounded hd hz)
    (mem_ball_self (by norm_num)) hf z hz

end LeanLibrary.HolomorphicCollar

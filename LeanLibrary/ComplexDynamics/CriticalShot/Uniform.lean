module

public import LeanLibrary.ComplexDynamics.CriticalShot.Projection

/-! CriticalShot — Uniform. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalShot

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


open LeanLibrary.MovingPhase
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

theorem based (hf : h ∈ baseClass) : ∃ S, CriticalInverse.Based h S := by
  rcases hf with he|⟨φ,hφ,he⟩
  · exact ⟨_,Or.inl ⟨he,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨φ,⟨hφ,he⟩,rfl⟩⟩

/-- Uniform in the base map. The lifted phase may approach zero. -/
theorem uniform_projection (s : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ h a v, Input h a → ‖a‖ ≤ δ → ‖v‖ ≤ s →
      ‖reciprocal h (tau a (fixedPt h a) v) - v‖ < ε := by
  by_contra hn
  push Not at hn
  choose g α V hi ha hv hbad using
    fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have ha' : Tendsto α atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => ha n) tendsto_one_div_add_atTop_nhds_zero_nat
  choose T hb using fun n => based (hi n).base
  obtain ⟨l,f,S,M,hl,hf,b⟩ := BaseLimit.subsequence ha' hb
  obtain ⟨z,_,u,hu,hz⟩ := (isCompact_closedBall (0:ℂ) s).tendsto_subseq
    (x := V ∘ l) (by intro i; simpa [mem_closedBall] using hv (l i))
  have hm := SourceMotion.moving_map b (hf.contains (mem_ball_self (by norm_num)))
  have ht := limit_projection hf.base (ha'.comp (hl.comp hu).tendsto_atTop)
    (g := g ∘ l ∘ u) (Eventually.of_forall fun _ => hi _) (hm.subsequence hu.tendsto_atTop) hz
  have he := (ht.sub hz).norm
  rw [sub_self,norm_zero] at he
  obtain ⟨i,hx⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact not_lt.mpr (hbad (l (u i))) hx

theorem disk (hs : 0 < s) (ht : t ∈ closedBall (-(s:ℂ)) (s/2)) :
    t.re ≤ -s/2 ∧ |t.im| ≤ s/2 ∧ s/2 ≤ ‖t‖ ∧ ‖t‖ ≤ 2*s := by
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at ht
  have hr := re_le_norm (t+s)
  have hi := abs_im_le_norm (t+s)
  rw [add_re,ofReal_re] at hr
  rw [add_im,ofReal_im,add_zero] at hi
  have hc : ‖(s:ℂ)‖ = s := by simp [abs_of_pos hs]
  have hl := norm_sub_le (t+s) (s:ℂ)
  rw [_root_.add_sub_cancel_right] at hl
  refine ⟨by linarith,hi.trans ht,?_,by linarith⟩
  linarith [(abs_le.mp (abs_re_le_norm t)).1]

end LeanLibrary.CriticalShot

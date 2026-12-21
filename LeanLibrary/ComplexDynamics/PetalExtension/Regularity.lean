module

public import LeanLibrary.ComplexDynamics.PetalExtension.Extension

/-! Analytic continuation across the seam, continuity at the critical point and the two ends. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalExtension

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S : Set ℂ} {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable (h : Clear f a B U) (p : Principal f S G)

include h p in
theorem analytic (hw : w ∈ closedStrip (B-1)) (hn : w ≠ 0) :
    AnalyticAt ℂ (extend a G U) w := by
  rcases lt_trichotomy w.re 1 with hu|hu|hu
  · have hb := p.analytic _ (left_window h hw hu hn)
    have ha := (h.analytic _ (successor hw)).comp (f := fun z => z+1)
      (analyticAt_id.add analyticAt_const)
    apply ((hb.comp (f := fun z => U (z+1)) ha).div analyticAt_const (turn_ne a)).congr
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hu)] with z hz
    exact (left_value hz).symm
  · apply (h.analytic _ (to_band hw hu.ge)).congr
    filter_upwards [edge_germ h p hu] with z hz
    rcases le_or_gt 1 z.re with hl|hl
    · exact (right_value hl).symm
    rw [left_value hl,hz,mul_div_cancel_left₀ _ (turn_ne a)]
  · apply (h.analytic _ (to_band hw hu.le)).congr
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hu)] with z hz
    exact (right_value hz.le).symm

theorem zero_mem (hB : 3 ≤ B) : (0:ℂ) ∈ closedStrip (B-1) := by
  rw [closedStrip,mem_ofPred_eq,zero_re];constructor <;> linarith

include h p in
theorem critical_limit : ContinuousWithinAt (extend a G U) (closedStrip (B-1)) 0 := by
  rw [Metric.continuousWithinAt_iff,vertex h]
  intro δ hd
  have ha := (h.analytic _ (one_band h.width)).continuousAt
  have hm := p.boundary.div_const (turn a)
  obtain ⟨r,hr,hg⟩ := Metric.continuousWithinAt_iff.mp hm δ hd
  obtain ⟨s,hs,hh⟩ := Metric.continuousAt_iff.mp ha r hr
  refine ⟨min s 1,lt_min hs one_pos,?_⟩
  intro w hw ht
  by_cases hn : w = 0
  · rw [hn,vertex h,dist_self];exact hd
  rw [dist_zero_right,lt_min_iff] at ht
  have hu := (re_le_norm w).trans_lt ht.2
  rw [left_value hu]
  apply hg (left_window h hw hu hn)
  rw [← h.mark]
  exact hh (by simpa [dist_eq_norm] using ht.1)

include h p in
theorem continuous : ContinuousOn (extend a G U) (closedStrip (B-1)) := by
  intro w hw
  by_cases hn : w = 0
  · rw [hn];exact critical_limit h p
  exact (analytic h p hw hn).continuousAt.continuousWithinAt

include h p in
theorem ends {l : Filter ℂ} (hl : ∀ᶠ z in l, z ∈ closedStrip (B-1)) :
    (Tendsto im l atTop → Tendsto (extend a G U) l (𝓝 0)) ∧
    (Tendsto im l atBot → Tendsto (extend a G U) l (𝓝 (fixedPt f a))) := by
  have hm : ∀ᶠ z in l ⊓ 𝓟 {w : ℂ | 1 ≤ w.re}, z ∈ band B := by
    rw [eventually_inf_principal]
    exact hl.mono fun _ hw => to_band hw
  have hn : ∀ᶠ z : ℂ in map (fun w : ℂ => w+1) l, z ∈ band B :=
    eventually_map.mpr (hl.mono fun _ hw => successor hw)
  have he : im ∘ (fun w : ℂ => w+1) = im := by funext w;simp
  constructor
  · intro ht
    have hu := (h.ends hn).1 (by rwa [tendsto_map'_iff,he])
    have hv := ((p.analytic _ zero_window).continuousAt.tendsto.comp
      (show Tendsto (fun w => U (w+1)) l (𝓝 0) from hu)).div_const (turn a)
    rw [p.origin,zero_div] at hv
    exact Tendsto.if (p := fun w : ℂ => 1 ≤ w.re)
      ((h.ends hm).1 (ht.mono_left inf_le_left)) (hv.mono_left inf_le_left)
  · intro ht
    have hu := (h.ends hn).2 (by rwa [tendsto_map'_iff,he])
    have hv := ((p.analytic _ h.second).continuousAt.tendsto.comp
      (show Tendsto (fun w => U (w+1)) l (𝓝 (fixedPt f a)) from hu)).div_const (turn a)
    rw [lower_identification h p,mul_div_cancel_left₀ _ (turn_ne a)] at hv
    exact Tendsto.if (p := fun w : ℂ => 1 ≤ w.re)
      ((h.ends hm).2 (ht.mono_left inf_le_left)) (hv.mono_left inf_le_left)

end LeanLibrary.PetalExtension

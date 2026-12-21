module

public import LeanLibrary.ComplexDynamics.MarkedCut.Result

/-! Continuation of the critical inverse along the marked vertical line. -/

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

def edge := {w : ℂ | w.re = 1}

def point (s : ℝ) (u : ℝ) : ℂ := s+u*I

theorem point_re (s u : ℝ) : (point s u).re = s := by simp [point]
theorem point_im (s u : ℝ) : (point s u).im = u := by simp [point]
theorem on_edge (u : ℝ) : point 1 u ∈ edge := point_re _ _

theorem edge_connected : IsPreconnected edge := by
  suffices Convex ℝ edge from this.isPreconnected
  intro z hz w hw x y _ _ he
  change (x • z + y • w).re = 1
  rw [add_re,smul_re,smul_re,show z.re = 1 from hz,show w.re = 1 from hw]
  simpa using he

theorem edge_frequent (hw : w ∈ edge) : ∃ᶠ z in 𝓝[≠] w, z ∈ edge := by
  have hn : edge.Nontrivial := by
    refine ⟨_,on_edge 0,_,on_edge 1,?_⟩
    intro he
    have hh := congrArg Complex.im he
    rw [point_im,point_im] at hh
    exact zero_ne_one hh
  exact frequently_mem_iff_neBot.mpr (edge_connected.preperfect_of_nontrivial hn w hw)

theorem turn_ne (a : ℂ) : turn a ≠ 0 := Complex.exp_ne_zero _

variable (h : Clear f a B U) (p : Principal f S G)

include h in
theorem line_limits (s : ℝ) (hs : 1 ≤ s) (hu : s ≤ B) :
    Tendsto (U ∘ point s) atTop (𝓝 0) ∧
    Tendsto (U ∘ point s) atBot (𝓝 (fixedPt f a)) := by
  have hm (l : Filter ℝ) : ∀ᶠ w in map (point s) l, w ∈ band B := by
    rw [eventually_map]
    filter_upwards with u
    exact ⟨show 1 ≤ (point s u).re by rwa [point_re],by rwa [point_re]⟩
  have hi : im ∘ point s = id := funext (point_im s)
  constructor
  · exact (h.ends (hm atTop)).1 (by rw [tendsto_map'_iff,hi];exact tendsto_id)
  · exact (h.ends (hm atBot)).2 (by rw [tendsto_map'_iff,hi];exact tendsto_id)

include h in
theorem edge_inside (hw : w ∈ edge) : w ∈ band B :=
  ⟨show 1 ≤ w.re from (show w.re = 1 from hw).ge,
    (show w.re = 1 from hw).le.trans h.width⟩

include h in
theorem next_inside (hw : w ∈ edge) : U (w+1) ∈ CriticalInverse.window := by
  have hr : (w+1).re = 2 := by rw [add_re,one_re,show w.re = 1 from hw];norm_num
  have hl : w.re ≤ 2 := by rw [show w.re = 1 from hw]; norm_num
  refine h.slit _ (shifted_band h.room (edge_inside h hw) hl) hr.le ?_
  intro he
  rw [he,one_re] at hr;norm_num at hr

include h p in
theorem edge_analytic :
    AnalyticOnNhd ℂ (fun w => G (U (w+1))) edge ∧
    AnalyticOnNhd ℂ (fun w => turn a * U w) edge := by
  refine ⟨?_,fun _ hw => analyticAt_const.mul (h.analytic _ (edge_inside h hw))⟩
  intro w hw
  have hl : w.re ≤ 2 := by rw [show w.re = 1 from hw]; norm_num
  have ha := h.analytic _ (shifted_band h.room (edge_inside h hw) hl)
  exact (p.analytic _ (next_inside h hw)).comp (f := fun z => U (z+1))
    (ha.comp (f := fun z => z+1) (analyticAt_id.add analyticAt_const))

include h p in
theorem edge_agreement : EqOn (fun w => G (U (w+1))) (fun w => turn a * U w) edge := by
  obtain ⟨hl,hr⟩ := edge_analytic h p
  have ht := (line_limits h 1 le_rfl h.width).1.const_mul (turn a)
  rw [mul_zero] at ht
  obtain ⟨s,hs⟩ := (ht.eventually (eventually_eventually_nhds.mpr p.local_left)).exists
  have he := on_edge s
  apply hl.eqOn_of_preconnected_of_frequently_eq hr edge_connected he
  have hf := (hr _ he).continuousAt.eventually hs
  apply ((edge_frequent he).and_eventually (hf.filter_mono nhdsWithin_le_nhds)).mono
  intro w hw
  have hu : w.re ≤ 2 := by rw [show w.re = 1 from hw.1];norm_num
  have h1 := edge_inside h hw.1
  have hx := (h.abel _ h1 _ (shifted_band h.room h1 hu)).mpr rfl
  change G (U (w+1)) = turn a * U w
  rw [← hx]
  exact hw.2

include h p in
theorem edge_germ (hw : w ∈ edge) :
    ∀ᶠ z in 𝓝 w, G (U (z+1)) = turn a * U z := by
  obtain ⟨hl,hr⟩ := edge_analytic h p
  exact ((hl w hw).frequently_eq_iff_eventually_eq (hr w hw)).mp
    ((edge_frequent hw).mono fun _ hz => edge_agreement h p hz)

include h p in
theorem lower_identification : G (fixedPt f a) = turn a * fixedPt f a := by
  have hl := (line_limits h 1 le_rfl h.width).2.const_mul (turn a)
  have ht := (line_limits h 2 (by norm_num) (by linarith [h.room])).2
  have hr := (p.analytic _ h.second).continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique_of_eventuallyEq hr hl
  filter_upwards with s
  have he := edge_agreement h p (on_edge s)
  change G (U (point 1 s+1)) = turn a * U (point 1 s) at he
  rw [show point 1 s+1 = point 2 s by unfold point;push_cast;ring] at he
  exact he

end LeanLibrary.PetalExtension

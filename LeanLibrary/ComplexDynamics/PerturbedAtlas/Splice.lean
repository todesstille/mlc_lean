module

public import LeanLibrary.ComplexDynamics.PerturbedAtlas.Time

/-! Projecting a marked patch and joining it to both infinite ends. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PerturbedAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

def projection (s : ℂ) (E : Label → ℂ → ℂ) (i : Label) (w : ℂ) :=
  criticalValue * cylinder s (E i w)

theorem Patch.atlas (p : Patch h a s U B n (cell s) E)
    (d : NormalizedTransit.Normalized h a B U) (hs : Sign s) : Atlas s (projection s E) where
  sign := hs
  nonzero := fun _ _ _ => mul_ne_zero (by norm_num [criticalValue]) (Complex.exp_ne_zero _)
  continuous := fun i => continuousOn_const.mul
    ((show Continuous (cylinder s) from continuous_iff_continuousAt.mpr fun _ =>
      analytic_cylinder.continuousAt).comp_continuousOn (p.continuous i))
  regular := fun i w hw hn hm => analyticWithinAt_const.mul
    (analytic_cylinder.comp_analyticWithinAt (p.analytic i w hw hn hm))
  equivalent := by
    intro i j w v hw hv hi hj
    rw [projection,projection,mul_right_inj' (by norm_num [criticalValue] : criticalValue ≠ 0)]
    exact p.equal d hs hw hv hi hj

def bounded (s : ℂ) (H : ℝ) (i : Label) := {w ∈ cell s i | s.re*w.im ≤ H+1}

def splice (s : ℂ) (H : ℝ) (E : Label → ℂ → ℂ) (F : ℂ → ℂ) (i : Label) (w : ℂ) :=
  if s.re*w.im ≤ H+1 then E i w else F w

variable {F : ℂ → ℂ}

theorem at_top (hs : Sign s) (hw : w ∈ cell s i) (hH : 13 < H) (ht : H ≤ s.re*w.im) :
    i = .a ∧ H ≤ |w.im| := by
  refine ⟨hw.2.2.resolve_left (by linarith),?_⟩
  rw [← CylinderEnd.height hs]
  exact ht.trans (le_abs_self _)

theorem bottom (hw : w ∈ bounded s H i) :
    splice s H E F i w = E i w := by simp [splice,hw.2]

theorem bounded_near (_hw : w ∈ cell s i) (ht : s.re*w.im < H+1) :
    bounded s H i ∈ 𝓝[cell s i] w := by
  filter_upwards [self_mem_nhdsWithin,
    (height_continuous s).continuousWithinAt (gt_mem_nhds ht)] with z hz ht'
  exact ⟨hz,le_of_lt ht'⟩

/-- The only overlap requirement is univalent physical pullback on a compact band. -/
def Overlap (h : ℂ → ℂ) (a s : ℂ) (U : ℂ → ℂ) (H : ℝ) (n : ℕ)
    (E : Label → ℂ → ℂ) : Prop :=
  ∀ w ∈ bounded s H .a, H ≤ s.re*w.im → Trip h a n (U (E .a w)) (U w)

variable (hi : Input h a) (d : NormalizedTransit.Normalized h a B U)
  (hs : Sign s) (hH : 13 < H)
  (p : Patch h a s U B n (bounded s H) E) (q : High h a U F B r H n)
  (ho : Overlap h a s U H n E) (hl : 3 ≤ a⁻¹.re-5003*r)

theorem high_inner (hh : 3 ≤ a⁻¹.re-5003*r) (hz : z ∈ rightBand a r B) :
    z ∈ innerBand B := ⟨hh.trans hz.1,hz.2⟩

include hi d hs hH p q ho hl in
theorem agree (hw : w ∈ cell s i) (ht : H ≤ s.re*w.im) :
    splice s H E F i w = F w := by
  obtain ⟨rfl,hh⟩ := at_top hs hw hH ht
  unfold splice
  split_ifs with h
  · have hb : w ∈ bounded s H .a := ⟨hw,h⟩
    exact d.univalent (inside (p.range _ _ hb)) (inside (high_inner hl (q.position _ hw.1 hh)))
      ((ho w hb ht).unique (q.orbit w hw.1 hh) hi)
  rfl

include hi d hs hH p q ho hl in
theorem agree_near (_hw : w ∈ cell s i) (ht : H < s.re*w.im) :
    splice s H E F i =ᶠ[𝓝[cell s i] w] F := by
  filter_upwards [self_mem_nhdsWithin,
    (height_continuous s).continuousWithinAt (lt_mem_nhds ht)] with z hz ht'
  exact agree hi d hs hH p q ho hl hz (le_of_lt ht')

include hi d hs hH p q ho hl in
theorem combined :
    Patch h a s U B n (cell s) (splice s H E F) := by
  have eq {i : Label} {w : ℂ} (hw : w ∈ cell s i) (ht : H ≤ s.re*w.im) :=
    agree hi d hs hH p q ho hl hw ht
  constructor
  · intro i w hw
    by_cases hc : s.re*w.im ≤ H+1
    · rw [bottom (show w ∈ bounded s H i from ⟨hw,hc⟩)]
      exact p.range _ _ ⟨hw,hc⟩
    have ht : H ≤ s.re*w.im := by linarith
    rw [eq hw ht]
    exact high_inner hl (q.position _ hw.1 (at_top hs hw hH ht).2)
  · intro i w hw
    by_cases hc : s.re*w.im ≤ H+1
    · rw [bottom (show w ∈ bounded s H i from ⟨hw,hc⟩)]
      exact p.returns _ _ ⟨hw,hc⟩
    have ht : H ≤ s.re*w.im := by linarith
    rw [eq hw ht]
    exact (q.orbit _ hw.1 (at_top hs hw hH ht).2).last
  · intro i w hw
    rcases lt_or_ge (s.re*w.im) (H+1) with hc|hc
    · have h : w ∈ bounded s H i := ⟨hw,hc.le⟩
      exact ((p.continuous i w h).congr (fun _ hz => bottom hz) (bottom h)).mono_of_mem_nhdsWithin
        (bounded_near hw hc)
    have ht : H < s.re*w.im := by linarith
    exact (q.germ _ hw.1 (at_top hs hw hH ht.le).2).1.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (agree_near hi d hs hH p q ho hl hw ht) (eq hw ht.le)
  · intro i w hw hn hm
    rcases lt_or_ge (s.re*w.im) (H+1) with hc|hc
    · have h : w ∈ bounded s H i := ⟨hw,hc.le⟩
      exact ((p.analytic i w h hn hm).congr (fun _ hz => bottom hz) (bottom h)).mono_of_mem_nhdsWithin
        (bounded_near hw hc)
    have ht : H < s.re*w.im := by linarith
    exact (q.germ _ hw.1 (at_top hs hw hH ht.le).2).1.analyticWithinAt.congr_of_eventuallyEq
      (agree_near hi d hs hH p q ho hl hw ht) (eq hw ht.le)
  · intro i j w hw hv
    by_cases hc : s.re*w.im ≤ H+1
    · simp only [splice,ite_eq_left hc]
      exact p.same _ _ _ ⟨hw,hc⟩ ⟨hv,hc⟩
    have ht : H ≤ s.re*w.im := by linarith
    obtain ⟨rfl,_⟩ := at_top hs hw hH ht
    obtain ⟨rfl,_⟩ := at_top hs hv hH ht
    simp [Same]
  · intro i j w hw hv
    by_cases hc : s.re*w.im ≤ H+1
    · have hc' : s.re*(w+1).im ≤ H+1 := by simpa using hc
      simp only [splice,ite_eq_left hc,ite_eq_left hc']
      exact p.across _ _ _ ⟨hw,hc⟩ ⟨hv,hc'⟩
    have ht : H ≤ s.re*w.im := by linarith
    have ht' : H ≤ s.re*(w+1).im := by simpa using ht
    obtain ⟨rfl,hh⟩ := at_top hs hw hH ht
    obtain ⟨rfl,_⟩ := at_top hs hv hH ht'
    rw [eq hw ht,eq hv ht',q.next w hw.1 hh hv.1]
    simp [Across, show 0 ≤ s.re*w.im by linarith]

end LeanLibrary.PerturbedAtlas

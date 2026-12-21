module

public import LeanLibrary.ComplexDynamics.CylinderEnd.Displacement

/-! Regularity of the compact-to-infinite transition. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderEnd

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable (d : Charts f S A j g G H) (hs : Sign s) {i k : Label}

include d hs in
theorem analytic_entry (hw : w ∈ CubicLog.strip) (ht : 2 < s.re*w.im) :
    AnalyticAt ℂ (entry j g s) w := by
  have he := (enter d hs hw ht).1
  have hp : -physical j w ∈ slitPlane := by
    have hz := safe_slit (safe_sector (d.toData.image hw.1))
    rw [mem_slitPlane_iff,neg_re,neg_im]
    by_cases hn : (physical j w).im = 0
    · left;by_contra! h
      exact real_misses (by linarith : 0 ≤ (physical j w).re) hn hz
    exact Or.inr (neg_ne_zero.mpr hn)
  have ha : AnalyticAt ℂ (SheetVertex.side j id s) w :=
    analyticAt_const.mul ((up_analytic hp).comp (d.physical_map.analytic w hw.1))
  have hb := (d.inverse.branch.analytic _ he).comp ha
  exact (d.inverse.branch.analytic _ (d.inverse.branch.maps he)).comp (f := g ∘ SheetVertex.side j id s) hb

theorem height_continuous (s : ℂ) : Continuous (fun w : ℂ => s.re*w.im) :=
  continuous_const.mul continuous_im

include d hs in
theorem continuous_lift (i : Label) : ContinuousOn (lift j g G H s i) (cell s i) := by
  intro w hw
  by_cases hh : i = .a ∧ 2 < s.re*w.im
  · obtain ⟨rfl,ht⟩ := hh
    apply (analytic_entry d hs hw.1 ht).continuousAt.continuousWithinAt.congr_of_eventuallyEq
      _ (high_lift d hs hw.1 ht)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((height_continuous s).continuousAt (lt_mem_nhds ht))]
      with z hz ht'
    exact high_lift d hs hz.1 ht'
  have he : rectangle ∈ 𝓝[cell s i] w := by
    rw [mem_nhdsWithin_iff_eventually]
    by_cases hi : i = .a
    · have ht : s.re*w.im < 13 := by linarith [not_lt.mp (fun h => hh ⟨hi,h⟩)]
      filter_upwards [(height_continuous s).continuousAt (gt_mem_nhds ht)] with z hz hm
      by_contra hn
      exact (high hs hm hn).1.not_gt hz
    exact Eventually.of_forall fun _ hz => by_contra fun hn => hi (high hs hz hn).2
  have h := mem_of_mem_nhdsWithin hw he
  apply ((continuous_block d hs i w h).mono_of_mem_nhdsWithin he).congr_of_eventuallyEq _
    (low_lift h i)
  filter_upwards [he] with z hz using low_lift hz i

def inside (s : ℂ) (i : Label) := {w : ℂ | 1 < w.re ∧ w.re < 2 ∧
    -13 < s.re*w.im ∧ (s.re*w.im < 13 ∨ i = .a)}

theorem inside_open (s : ℂ) (i : Label) : IsOpen (inside s i) := by
  by_cases hi : i = .a
  · simp only [inside,hi,or_true,and_true]
    exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt continuous_const (height_continuous s)))
  simp only [inside,hi,or_false]
  exact (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const (height_continuous s)).inter
        (isOpen_lt (height_continuous s) continuous_const)))

theorem inside_cell : inside s i ⊆ cell s i := fun _ h =>
  ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.1.le,h.2.2.2.imp_left le_of_lt⟩

include d hs in
theorem analytic_lift (i : Label) : AnalyticOnNhd ℂ (lift j g G H s i) (inside s i) := by
  intro w hw
  have hm := (inside_open s i).mem_nhds hw
  by_cases ht : 2 < s.re*w.im ∧ i = .a
  · obtain ⟨ht,rfl⟩ := ht
    apply (analytic_entry d hs (inside_cell hw).1 ht).congr
    filter_upwards [hm,(height_continuous s).continuousAt (lt_mem_nhds ht)] with z hz h
    exact (high_lift d hs (inside_cell hz).1 h).symm
  have hu : s.re*w.im < 13 := hw.2.2.2.elim id fun h =>
    lt_of_le_of_lt (not_lt.mp fun he => ht ⟨he,h⟩) (by norm_num)
  have he : rectangle ∈ 𝓝 w := by
    filter_upwards [hm,(height_continuous s).continuousAt (gt_mem_nhds hu)] with z hz h
    by_contra hn
    exact (high hs (inside_cell hz) hn).1.not_gt h
  have hn : w ≠ 1 := fun h => hw.1.ne (by rw [h,one_re])
  have ht' : w ≠ 2 := fun h => hw.2.1.ne (by rw [h];norm_num)
  apply (analytic_block d hs i (mem_of_mem_nhds he) hn ht').congr
  filter_upwards [he] with z hz using (low_lift hz i).symm

end LeanLibrary.CylinderEnd

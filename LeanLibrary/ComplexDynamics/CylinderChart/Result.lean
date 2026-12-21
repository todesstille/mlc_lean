module

public import LeanLibrary.ComplexDynamics.CylinderChart.Analytic

/-! The two holomorphic injections of the punctured collar into the repelling cylinders. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

variable (d : Charts f S A j g G H) (hs : Sign s) (hr : Repelling f g Ψ)

include d hs in
theorem regular_lift (i : Label) (hw : w ∈ cell s i) (hn : w ≠ 1) (hm : w ≠ 2) :
    AnalyticWithinAt ℂ (lift j g G H s i) (cell s i) w := by
  by_cases hh : i = .a ∧ 2 < s.re*w.im
  · obtain ⟨rfl,ht⟩ := hh
    apply (analytic_entry d hs hw.1 ht).analyticWithinAt.congr_of_eventuallyEq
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
  apply (analytic_block d hs i h hn hm).analyticWithinAt.congr_of_eventuallyEq _ (low_lift h i)
  filter_upwards [he] with z hz using low_lift hz i

include d hs hr in
theorem atlas : Atlas s (shadow j g G H Ψ s) where
  sign := hs
  nonzero := fun _ _ _ => shadow_ne _
  continuous := continuous_shadow d hs hr
  regular := fun i _ hw hn hm => analytic_cylinder.comp_analyticWithinAt
    ((hr.analytic _ (lift_mem d hs hw)).comp_analyticWithinAt (regular_lift d hs i hw hn hm))
  equivalent := fun _ _ _ _ hw hv hi hk => all_panels d hs hr hw hv (avoids hi) (avoids hk)

include d hs hr in
theorem punctured_injection :
    let F := descend s (shadow j g G H Ψ s)
    AnalyticOnNhd ℂ F punctured ∧ InjOn F punctured ∧ ∀ z ∈ punctured, F z ≠ 0 :=
  ⟨(atlas d hs hr).analytic,(atlas d hs hr).inj,fun _ hz => (atlas d hs hr).ne hz⟩

end LeanLibrary.CylinderChart

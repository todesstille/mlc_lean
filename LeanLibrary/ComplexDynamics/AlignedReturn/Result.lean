module

public import LeanLibrary.ComplexDynamics.AlignedReturn.Projection

/-! The compact three-block diagram in the repelling cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AlignedReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalEdge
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

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}

/-- The diagram specifies all the identifications, including both vertices. -/
def Identified (s : ℂ) (i : Label) (w : ℂ) (k : Label) (v : ℂ) : Prop :=
  (v = w ∧ Same i k w) ∨ (v = w + 1 ∧ Across s i k w) ∨ (w = v + 1 ∧ Across s k i v)

def imageBlock (j g G H Ψ : ℂ → ℂ) (s : ℂ) (i : Label) (w : ℂ) :=
  cylinder s (Ψ (block j g G H s i w))

variable (d : Charts f S A j g G H) (hs : Sign s) (hr : Repelling f g Ψ)

include d hs hr in
theorem identified_iff (i k : Label) (hw : w ∈ rectangle) (hv : v ∈ rectangle) :
    imageBlock j g G H Ψ s i w = imageBlock j g G H Ψ s k v ↔ Identified s i w k v := by
  rw [imageBlock,imageBlock,cylinder_return hs d.inverse.branch hr
    (block_in d hs i hw) (block_in d hs k hv),shifts d hs i k hw hv,shifts d hs k i hv hw]
  unfold Identified
  have he : w = v ∧ Same k i v ↔ v = w ∧ Same i k w := by
    by_cases h : w = v
    · subst v;rw [← same_level d hs k i hw,← same_level d hs i k hw,eq_comm (a := block _ _ _ _ _ k _)]
    simp [h,Ne.symm h]
  rw [he];tauto

include d hs in
theorem continuous_block (i : Label) : ContinuousOn (block j g G H s i) rectangle := by
  cases i with
  | a => exact continuousOn_const.mul (d.continuous_tile hs)
  | c => exact continuousOn_const.mul (d.continuous_tile (flip hs))
  | b =>
    have h : ContinuousOn (SheetVertex.line j H) rectangle :=
      d.inverse.continuous.comp
        (fun w hw => (d.physical_map.analytic w hw.1).continuousAt.continuousWithinAt)
        (fun w hw => d.toData.band hw)
    have h' : ContinuousOn (SheetVertex.side j H s) rectangle :=
      continuousOn_const.mul (fun w hw => (up_analytic (d.inverse.right _
        (d.toData.band hw)).negative).continuousAt.comp_continuousWithinAt (f := SheetVertex.line j H) (h w hw))
    exact d.inverse.branch.analytic.continuousOn.comp h' (fun w hw => companion_in d hs hw)

include d hs in
theorem analytic_block (i : Label) (hw : w ∈ rectangle) (hn : w ≠ 1) (hm : w ≠ 2) :
    AnalyticAt ℂ (block j g G H s i) w := by
  cases i with
  | a => exact analyticAt_const.mul (d.analytic_tile hs hw hn hm)
  | c => exact analyticAt_const.mul (d.analytic_tile (flip hs) hw hn hm)
  | b =>
    have hn' : physical j w ≠ criticalValue := by
      rw [← d.physical_map.marked]
      exact d.physical_map.injective.ne hw.1 AttractingSector.one_mem hn
    have h : AnalyticAt ℂ (SheetVertex.line j H) w :=
      (d.inverse.analytic _ (d.toData.band hw) hn').comp (d.physical_map.analytic w hw.1)
    have h' : AnalyticAt ℂ (SheetVertex.side j H s) w :=
      analyticAt_const.mul ((up_analytic (d.inverse.right _ (d.toData.band hw)).negative).comp (f := SheetVertex.line j H) h)
    exact (d.inverse.branch.analytic _ (companion_in d hs hw)).comp h'

theorem analytic_cylinder : AnalyticAt ℂ (cylinder s) w :=
  (analyticAt_const.mul analyticAt_id).cexp

include d hs hr in
theorem continuous_image (i : Label) : ContinuousOn (imageBlock j g G H Ψ s i) rectangle :=
  (show Continuous (cylinder s) from continuous_iff_continuousAt.mpr
    (fun _ => analytic_cylinder.continuousAt)).comp_continuousOn
    (hr.analytic.continuousOn.comp (continuous_block d hs i) (fun _ hw => block_in d hs i hw))

include d hs hr in
theorem analytic_image (i : Label) (hw : w ∈ rectangle) (hn : w ≠ 1) (hm : w ≠ 2) :
    AnalyticAt ℂ (imageBlock j g G H Ψ s i) w :=
  analytic_cylinder.comp ((hr.analytic _ (block_in d hs i hw)).comp (analytic_block d hs i hw hn hm))

end LeanLibrary.AlignedReturn

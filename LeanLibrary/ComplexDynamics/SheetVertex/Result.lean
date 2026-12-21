module

public import LeanLibrary.ComplexDynamics.SheetVertex.Tiles

/-! The compact critical blocks, including the two ramified corners. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVertex

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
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

variable (d : Charts f S A j g G H)

include d in
theorem Charts.analytic_line (hw : w ∈ rectangle) (hn : w ≠ 1) :
    AnalyticAt ℂ (line j G) w := by
  have hh : physical j w ≠ criticalValue := by
    rw [← d.physical_map.marked]
    exact d.physical_map.injective.ne hw.1 AttractingSector.one_mem hn
  exact (d.inverse.first.analytic _ ((d.toData.image hw.1).window hh)).comp
    (d.physical_map.analytic w hw.1)

include d in
theorem Charts.analytic_tile (hs : Sign s) (hw : w ∈ rectangle) (hn : w ≠ 1) (hm : w ≠ 2) :
    AnalyticAt ℂ (tile j g G s) w := by
  have hp := up_analytic (d.inverse.left _ (d.toData.band hw)).negative
  have ha : AnalyticAt ℂ (side j G s) w :=
    analyticAt_const.mul (hp.comp (f := line j G) (d.analytic_line hw hn))
  have hc := (d.inverse.branch.analytic _ (d.side_mem hs hw hm)).comp ha
  have he : AnalyticAt ℂ (next j g G s) w := by
    apply (hc.pow 2).congr
    filter_upwards [eventually_ne_nhds hm] with z hz
    exact (ite_eq_right hz).symm
  exact (up_analytic (d.pulled hs hw).1.negative).comp he

include d in
theorem Charts.pullback_injective (hs : Sign s) (n : ℕ) :
    InjOn (fun w => g^[n] (tile j g G s w) ^ 2) rectangle := by
  intro w hw z hz he
  dsimp only at he
  apply d.physical_map.injective hw.1 hz.1
  rw [← d.finite_time hs hw n,← d.finite_time hs hz n,he]

include d in
theorem Charts.physical_source (hs : Sign s) (n : ℕ) (hw : w ∈ rectangle) :
    g^[n] (tile j g G s w) ^ 2 ∈ S := by
  cases n with
  | zero =>
    rw [iterate_zero_apply,tile_sq]
    exact (d.pulled hs hw).1.source
  | succ n =>
    rw [iterate_succ_apply']
    exact d.inverse.branch.source _ (d.inverse.branch.maps.iterate n (d.tile_in hs hw))

theorem closed_blocks (hf : Based f S) :
    ∃ A j g G H Ψ, Charts f S A j g G H ∧ RepellingFatou.Repelling f g Ψ := by
  obtain ⟨A,j,g,G,H,d⟩ := charts hf
  obtain ⟨Ψ,hΨ⟩ := RepellingFatou.repel d.inverse.branch
  exact ⟨A,j,g,G,H,Ψ,d,hΨ⟩

end LeanLibrary.SheetVertex

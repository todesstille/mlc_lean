module

public import LeanLibrary.ComplexDynamics.HighOverlap.Cone

/-! The entire physical orbit stays in the univalence disk, uniformly in the chosen depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighOverlap

open LeanLibrary.ParabolicReturn LeanLibrary.PerturbedAtlas

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

open LeanLibrary.CompactDiagram LeanLibrary.RepellingFatou
open LeanLibrary.FixedPointSplitting LeanLibrary.QuantitativeInverse
open LeanLibrary.SourceMotion LeanLibrary.AnalyticMotion
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

theorem projected_side (hs : Sign s) (j : ℂ → ℂ) (w : ℂ) :
    project (SheetVertex.side j id s w) = j w := by
  rw [project,side_sq hs,SheetVertex.line,id_eq,physical,div_div_eq_mul_div]
  ring

theorem large_time (d : Charts f S A j g G J) (hw : w ∈ CubicLog.strip) :
    4*(1+‖w‖) ≤ 8/3*‖j w‖ := by
  have ht := (d.physical_map.ends _ hw.1).2
  have hn := (d.physical_map.small _ hw.1).1
  unfold physical at ht hn
  have hp : 0 < ‖j w‖ := norm_pos_iff.mpr (by intro h;rw [h,div_zero] at hn;contradiction)
  rw [norm_div,norm_neg,norm_ofNat,div_mul_eq_mul_div] at ht
  exact (div_le_iff₀ hp).mp ht

theorem physical_path (hg : Branch f S g) (hu : u ∈ X)
    (hm : 10^9 ≤ margin (project u)) (n : ℕ) (hk : m ≤ n) :
    f^[m] ((g^[n] u)^2) ∈ localDisk := by
  have he : g^[n] u = g^[m] (g^[n-m] u) := by
    rw [← iterate_add_apply,Nat.add_sub_of_le hk]
  rw [he,hg.physical _ (hg.maps.iterate _ hu)]
  exact stays hg hu hm _

theorem all_steps (d : Charts f S A j g G J) (hs : Sign s) (hw : w ∈ CubicLog.strip)
    (hh : 10^13 ≤ s.re*w.im) (n : ℕ) (hk : m ≤ depth n) :
    f^[m] (CompactDiagram.start j g G J s n .a w) ∈ localDisk := by
  have ht : 2 < s.re*w.im := by linarith
  have h₀ : 10^13 ≤ |w.im| := by
    rw [← CylinderEnd.height hs]
    exact hh.trans (le_abs_self _)
  have hc := cone (strip_ends d.tilted d.chart hw.1 hw.2 (by linarith)).1
  have hm : 10^9 ≤ margin (project (SheetVertex.side j id s w)) := by
    rw [projected_side hs]
    linarith [large_time d hw,abs_im_le_norm w]
  have hu := (enter d hs hw ht).1
  rw [CompactDiagram.start,high_lift d hs hw ht,CylinderEnd.entry]
  have he : g^[n+1] (g (g (SheetVertex.side j id s w))) =
      g^[depth n] (SheetVertex.side j id s w) := rfl
  rw [he]
  exact physical_path d.inverse.branch hu hm _ hk

end LeanLibrary.HighOverlap

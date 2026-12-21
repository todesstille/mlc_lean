module

public import LeanLibrary.ComplexDynamics.MarkedBlock.Wedge

/-! The principal analytic inverse agrees with the attracting chart along the full seam. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedBlock

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

theorem shifted (hw : w ∈ target) : w+1 ∈ target := by
  change 1 ≤ w.re at hw
  change 1 ≤ (w+1).re
  rw [add_re,one_re];linarith

variable (d : Data f S A j g G H)

include d in
theorem Data.image (hw : w ∈ target) : sectorImage (physical j w) := by
  rw [sectorImage,unproject]
  exact d.chart.maps hw

include d in
theorem Data.band (hw : w ∈ rectangle) : physical j w ∈ CriticalPair.band := by
  refine ⟨d.image hw.1,?_⟩
  rw [unproject]
  have hs := d.strip.bounded _ hw.1 hw.2.1 hw.2.2
  have he := norm_le_norm_sub_add (j w) 27
  rw [norm_ofNat] at he;linarith

include d in
theorem Data.next (hw : w ∈ target) : physical j (w+1) ∈ CriticalInverse.window := by
  apply (d.image (shifted hw)).window
  intro hh
  rw [← d.physical_map.marked] at hh
  have he := d.physical_map.injective (shifted hw) AttractingSector.one_mem hh
  have hn := congrArg Complex.re he
  rw [add_re,one_re] at hn
  change 1 ≤ w.re at hw;linarith

include d in
theorem Data.seam : EqOn (fun w => G (physical j (w+1))) (physical j) target := by
  have hp := d.inverse.first.toPrincipal
  have ha : AnalyticOnNhd ℂ (fun w => G (physical j (w+1))) target :=
    fun w hw => (hp.analytic _ (d.next hw)).comp (f := fun z => physical j (z+1))
      ((d.physical_map.analytic _ (shifted hw)).comp (f := fun z => z+1)
        (analyticAt_id.add analyticAt_const))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hp.local_left
  let r := 2+3/δ
  have hr : 1 < r := by unfold r;linarith [div_pos (by norm_num : (0:ℝ)<3) hδ]
  have hm : (r:ℂ) ∈ target := by change 1 ≤ (r:ℂ).re;rw [ofReal_re];exact hr.le
  apply ha.eqOn_of_preconnected_of_eventuallyEq d.physical_map.analytic
    target_convex.isPreconnected hm
  have ht := continuous_re.continuousAt.eventually (lt_mem_nhds
    (show 1 < (r:ℂ).re by rw [ofReal_re]; exact hr))
  have hs : dist (physical j r) 0 < δ := by
    have hu := (d.physical_map.ends _ hm).2
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)] at hu
    rw [dist_zero_right]
    by_contra! h
    have hb := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1+r)
    have he : δ*(1+r) = 3*δ+3 := by unfold r;field_simp;ring
    linarith
  have hd := (d.physical_map.analytic _ hm).continuousAt.eventually
    (isOpen_ball.eventually_mem (show physical j r ∈ ball (0:ℂ) δ from hs))
  filter_upwards [ht,hd] with z hz hz'
  have hv : z ∈ target := le_of_lt hz
  change G (physical j (z+1)) = physical j z
  rw [← d.physical_map.add z hv]
  exact hh hz'

end LeanLibrary.MarkedBlock

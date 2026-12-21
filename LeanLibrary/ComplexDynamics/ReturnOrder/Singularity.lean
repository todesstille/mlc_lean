module

public import LeanLibrary.ComplexDynamics.CylinderChart.Result

public import Mathlib.Analysis.Meromorphic.Basic

/-! An isolated singularity of an injective holomorphic map has finite order. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnOrder

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

/-- An open image away from zero supplies a disk of omitted values near zero. -/
theorem omitted (hS : IsOpen S) (h0 : (0:ℂ) ∈ S)
    (ha : AnalyticOnNhd ℂ f (S \ {0})) (hi : InjOn f (S \ {0})) :
    ∃ b : ℂ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), ε ≤ ‖f z - b‖ := by
  have hh : S \ {(0:ℂ)} ∈ 𝓝[≠] 0 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hS.mem_nhds h0)) self_mem_nhdsWithin
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem hh
  have ho := hS.sdiff (isClosed_singleton (X := ℂ) (x := 0))
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha _ hx)).mp
    ⟨_,ho.mem_nhds hx,hi⟩
  have hn : x ≠ 0 := hx.2
  obtain ⟨U,V,hu,hv,hxU,h0V,hUV⟩ := t2_separation hn
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    (regular_image (inter_mem (ho.mem_nhds hx) (hu.mem_nhds hxU)) (ha _ hx) hd)
  refine ⟨f x,ε,hε,?_⟩
  filter_upwards [hh,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds h0V)] with z hz hV
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := he (mem_ball_iff_norm.mpr h)
  exact Set.disjoint_left.mp hUV (hi hy.1 hz hy' ▸ hy.2) hV

theorem meromorphic (hS : IsOpen S) (h0 : (0:ℂ) ∈ S)
    (ha : AnalyticOnNhd ℂ f (S \ {0})) (hi : InjOn f (S \ {0})) : MeromorphicAt f 0 := by
  obtain ⟨b,ε,hε,he⟩ := omitted hS h0 ha hi
  let G (z : ℂ) := (f z - b)⁻¹
  have hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ G z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hS.mem_nhds h0),self_mem_nhdsWithin,he]
      with z hz hn hh
    exact ((ha z ⟨hz,hn⟩).differentiableAt.sub_const b).inv
      (norm_pos_iff.mp (hε.trans_le hh))
  have hb : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖G z - G 0‖ ≤ 1/ε + ‖G 0‖ := by
    filter_upwards [he] with z hz
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [show G z = (f z-b)⁻¹ from rfl,norm_inv,← one_div]
    exact one_div_le_one_div_of_le hε hz
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hd (isBoundedUnder_of_eventually_le hb)
  let H := update G 0 ((𝓝[≠] 0).limUnder G)
  have hc : AnalyticAt ℂ H 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr ht)
    filter_upwards [hd,self_mem_nhdsWithin] with z hz hn
    apply hz.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (show z ≠ 0 from hn)] with t ht using update_of_ne ht _ _
  apply (hc.meromorphicAt.inv.add (MeromorphicAt.const b 0)).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [H,update_of_ne (show z ≠ 0 from hz),G]

end LeanLibrary.ReturnOrder

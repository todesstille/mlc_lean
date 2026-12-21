module

public import LeanLibrary.ComplexDynamics.CylinderChart.Pieces

/-! Analytic descent on the punctured collar, including the critical fibre. -/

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

variable {Q : Label → ℂ → ℂ}

theorem Atlas.ordinary (a : Atlas s Q) (hz : z ∈ punctured) (hn : model z ≠ criticalValue) :
    AnalyticAt ℂ (descend s Q) z := by
  obtain ⟨w,hw,he⟩ := ModelCollar.fundamental a.sign (ModelCollar.model_ne hz.1 hz.2)
  have hp := a.pieces hz hw he
  let I := {k : Key // z ∈ piece s w z k}
  have hg (k : I) : ∃ B, AnalyticAt ℂ B z ∧ EqOn (descend s Q) B (piece s w z k.1) := by
    have hm := k.2.2.1
    have ht : ¬ (argument s w z k.1 z = 1 ∨ argument s w z k.1 z = 2) := by
      rw [← vertices a.sign hm.1,← panel_model a.sign k.1.1 hm.1,k.2.2.2]
      exact hn
    have hb : AnalyticWithinAt ℂ (formula s w z Q k.1) (piece s w z k.1) z :=
      (a.regular _ _ hm (not_or.mp ht).1 (not_or.mp ht).2).comp
        (arg_analytic s w hz k.1).analyticWithinAt (fun _ hx => hx.2.1)
    obtain ⟨B,_,hB,hB'⟩ := hb.exists_analyticAt
    exact ⟨B,hB',fun _ hx => (hp.agree _ hx).trans (hB (mem_insert_of_mem _ hx))⟩
  choose B hB hE using hg
  apply AnalyticSelection.analytic B hB
  · filter_upwards [punctured_open.mem_nhds hz] with _ hx using a.continuous_descend hx
  filter_upwards [hp.local_cover] with x hx
  obtain ⟨k,hk,hx⟩ := hx
  exact ⟨⟨k,hk⟩,hE ⟨k,hk⟩ hx⟩

theorem isolated (z : ℂ) : ∀ᶠ x in 𝓝[≠] z, model x ≠ criticalValue := by
  have ha : AnalyticOnNhd ℂ model univ := fun _ _ =>
    analyticAt_id.mul ((analyticAt_const.add analyticAt_id).pow 2)
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => criticalValue) univ := fun _ _ => analyticAt_const
  refine ((ha z trivial).eventually_eq_or_eventually_ne (hb z trivial)).resolve_left ?_
  intro h
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ (mem_univ z) h (mem_univ 0)
  norm_num [model,criticalValue] at hh

theorem Atlas.analytic (a : Atlas s Q) : AnalyticOnNhd ℂ (descend s Q) punctured := by
  intro z hz
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (a.continuous_descend hz)
  filter_upwards [isolated z,mem_nhdsWithin_of_mem_nhds (punctured_open.mem_nhds hz)]
    with _ hn hx using (a.ordinary hx hn).differentiableAt

end LeanLibrary.CylinderChart

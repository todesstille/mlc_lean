module

public import LeanLibrary.ComplexDynamics.RepellingFatou.Entry

/-! Continue the local coordinate and retain the quantitative half-plane normalization. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

variable {R : ℝ} {Φ Ψ : ℂ → ℂ}

theorem open_petal (hf : f ∈ baseClass) (R : ℝ) : IsOpen (petal f R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have ha := (time_analytic hf hu.1).continuousAt
  have ho : IsOpen (plane R) := isOpen_lt continuous_const continuous_re
  exact inter_mem (open_X.mem_nhds hu.1) (ha (ho.mem_nhds hu.2))

theorem time_inj (hf : f ∈ baseClass) (hR : 67 ≤ R) : InjOn (time f) (petal f R) := by
  intro u hu v hv he
  have hl (z : ℂ) (hz : z ∈ petal f R) : point f (time f z) = z :=
    time_point hf hz.1 (hR.trans (le_of_lt (show R < _ from hz.2)))
  exact (hl u hu).symm.trans ((congrArg (point f) he).trans (hl v hv))

theorem local_abel (hg : Branch f S g) (hc : Chart f g R Φ) :
    IsAbelFatouCoordOn g (Φ ∘ time f) (petal f R) := by
  have hf := hg.based.base
  obtain ⟨_,ha,hi,hm,he⟩ := isAbelFatouCoordOn_iff.mp hc.abel
  have hR : 67 ≤ R := by linarith [hc.large]
  have hl (u : ℂ) (hu : u ∈ petal f R) :
      induced f g (time f u) = time f (g u) := by
    rw [induced,comp_apply,comp_apply,time_point hf hu.1 (hR.trans (le_of_lt (show R < _ from hu.2)))]
  refine isAbelFatouCoordOn_iff.mpr ⟨open_petal hf R,?_,?_,?_,?_⟩
  · exact fun _ hu => (ha _ hu.2).comp (time_analytic hf hu.1)
  · exact hi.comp (time_inj hf hR) (fun _ hu => hu.2)
  · intro u hu
    refine ⟨hg.maps hu.1,?_⟩
    change time f (g u) ∈ plane R
    rw [← hl u hu]
    exact hm hu.2
  · intro u hu
    rw [comp_apply,comp_apply,← hl u hu,he _ hu.2]

theorem absorbed (hg : Branch f S g) (R : ℝ) : Absorbed g X (petal f R) := by
  refine ⟨open_X,hg.analytic,hg.inj,hg.maps,?_⟩
  intro u hu
  obtain ⟨n,hn⟩ := (entry isCompact_singleton (singleton_subset_iff.mpr hu) R).exists
  exact ⟨n,hn hg (mem_singleton u)⟩

/-- The sign here is forward time, so one inverse step subtracts one. -/
structure Repelling (f g Ψ : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ Ψ X
  inj : InjOn Ψ X
  equation : ∀ u ∈ X, Ψ (g u) = Ψ u - 1
  local_chart : ∃ R Φ, Chart f g R Φ ∧ ∀ w ∈ plane R, Ψ (point f w) = -Φ w

theorem repel (hg : Branch f S g) : ∃ Ψ, Repelling f g Ψ := by
  obtain ⟨R,Φ,hc⟩ := chart_exists hg
  obtain ⟨ha,he⟩ := continue_abel (local_abel hg hc) (absorbed hg R)
  obtain ⟨_,han,hi,_,hh⟩ := isAbelFatouCoordOn_iff.mp ha
  refine ⟨fun z => -backward g (Φ ∘ time f) (petal f R) z,
    fun _ hu => (han _ hu).neg,fun _ hu _ hv h => hi hu hv (neg_injective h),
    fun u hu => ?_,R,Φ,hc,fun w hw => ?_⟩
  · rw [hh u hu];ring
  · have hf := hg.based.base
    have hm : point f w ∈ petal f R := by
      refine ⟨point_mem hf (by change R < w.re at hw; linarith [hc.large]),?_⟩
      change time f (point f w) ∈ plane R
      rwa [point_time hf]
    rw [he hm,comp_apply,point_time hf]

theorem Repelling.iter (hr : Repelling f g Ψ) (hg : Branch f S g) (hu : u ∈ X) (n : ℕ) :
    Ψ (g^[n] u) = Ψ u - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',hr.equation _ (hg.maps.iterate n hu),ih,Nat.cast_succ];ring

/-- Two-sheet form of the repelling-coordinate conclusion, with the
exceptional quadratic map included. -/
theorem repelling_coordinate (hf : Based f S) :
    ∃ g Ψ, Branch f S g ∧ Repelling f g Ψ := by
  obtain ⟨g,hg⟩ := branch_exists hf
  obtain ⟨Ψ,hΨ⟩ := repel hg
  exact ⟨g,Ψ,hg,hΨ⟩

end LeanLibrary.RepellingFatou

module

public import LeanLibrary.ComplexDynamics.Tuning.Resolvent
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-! Subsequential compactness of plane Cauchy transforms via reflexivity and point evaluation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}
variable {B : ℝ} {M : ℕ → ℂ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}

theorem supported_evaluation [Fact (1 ≤ p)] (hq : q < 2) [p.HolderConjugate q]
    (R : ℝ) (x : ℂ) : ∃ T : PlaneLp p →L[ℂ] ℂ, ∀ h : PlaneLp p,
      T h = cauchyTransform ((closedBall (0:ℂ) R).indicator (h : ℂ → ℂ)) x := by
  let S := closedBall (0:ℂ) R
  let η := S.indicator (fun _ => (1:ℂ))
  have hd : Data η 1 R := by
    refine ⟨(measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable,
      .of_forall fun z => ?_,.of_forall fun _ hz => indicator_of_notMem hz _⟩
    by_cases hz : z ∈ S <;> simp [η,hz]
  obtain ⟨A,_,ha⟩ := multiplier_operator hd (ContinuousLinearMap.id ℂ (PlaneLp p))
  obtain ⟨T,ht⟩ := point_functional (p:=p) hq R x
  refine ⟨T.comp A,fun h => ?_⟩
  have he : (A h : ℂ → ℂ) =ᵐ[volume] S.indicator (h : ℂ → ℂ) := by
    filter_upwards [ha h] with z hz
    by_cases hm : z ∈ S <;> simp [hz,η,hm]
  refine (ht (A h) ?_).trans (congrFun (cauchyTransform_congr_ae he) x)
  filter_upwards [he] with z hz hne
  exact hz.trans (indicator_of_notMem hne _)

theorem compact_transform (hp : 1 < p) (ht : p ≠ ∞) (hq : q < 2) [p.HolderConjugate q]
    (h : ∀ i, Beltrami.Controlled p R B (M i)) :
    ∃ (s : ℕ → ℕ) (v : ℂ → ℂ), StrictMono s ∧ MemLp v p volume ∧
      support v ⊆ closedBall 0 R ∧ TendstoLocallyUniformly (M ∘ s) (id + cauchyTransform v) atTop := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  choose v hv hs hb he using (fun i => h i)
  let u := fun i => (hv i).toLp (v i)
  have hu : IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B,forall_mem_range.mpr fun i => ?_⟩
    unfold u
    rw [Lp.norm_toLp]
    exact hb i
  have hc := isCompact_closure_toWeakSpace_of_isBounded
    (Lp.surjective_inclusionInDoubleDual (𝕜:=ℂ) hp ht) hu
  obtain ⟨w,s,hm,hw⟩ := tendsto_subseq_toWeakSpace_of_isCompact_closure hc (u:=u)
    (fun i => mem_range_self i)
  let S := closedBall (0:ℂ) R
  let b := S.indicator (w : ℂ → ℂ)
  have hb' : MemLp b p volume := (Lp.memLp w).indicator measurableSet_closedBall.nullMeasurableSet
  have hs' : support b ⊆ closedBall 0 R := support_indicator_subset
  refine ⟨s,b,hm,hb',hs',controlled_uniform hq (fun i => h (s i))
    (continuous_id.add (continuous_cauchyTransform_of_memLp hq hb' hs')) ?_⟩
  intro x
  obtain ⟨T,hT⟩ := supported_evaluation (p:=p) hq R x
  have hh := tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw T
  rw [hT w] at hh
  refine (hh.const_add x).congr' (.of_forall fun i => ?_)
  have ha : S.indicator (u (s i) : ℂ → ℂ) =ᵐ[volume] v (s i) := by
    filter_upwards [(hv (s i)).coeFn_toLp] with z hz
    by_cases hz' : z ∈ S
    · exact (indicator_of_mem hz' _).trans hz
    · exact (indicator_of_notMem hz' _).trans (notMem_support.mp (mt (fun h => hs (s i) h) hz')).symm
  change x + T (u (s i)) = M (s i) x
  unfold S at ha
  rw [he,hT,cauchyTransform_congr_ae ha]
  rfl

end LeanLibrary.Tuning

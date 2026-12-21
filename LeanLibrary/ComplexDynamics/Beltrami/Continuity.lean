module

public import LeanLibrary.ComplexDynamics.Beltrami.Reciprocal

/-! Continuity in the coefficient for normalized homeomorphisms and their inverses. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped ComplexConjugate
open HybridRigidity
variable {H : ℂ ≃ₜ ℂ} {ν : ℂ → ℂ}

theorem controlled_uniform {f : ℕ → ℂ → ℂ} {B : ℝ} (hq : q < 2) [p.HolderConjugate q]
    (hf : ∀ n, Controlled p R B (f n)) (hc : Continuous F)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (F z))) :
    TendstoLocallyUniformly f F atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  rw [eventually_atTop]
  by_contra! h
  choose m hm z hz hbad using h
  obtain ⟨x,_,s,hs,hl⟩ := hK.tendsto_subseq hz
  have hn := (tendsto_atTop_mono hm tendsto_id).comp hs.tendsto_atTop
  have ha := controlled_limit (f:=fun i => f (m (s i))) hq (fun i => hf (m (s i))) hl
  have hb : Tendsto (fun i => f (m (s i)) (z (s i))) atTop (𝓝 (F x)) := by
    simpa [comp_def] using ha.add ((ht x).comp hn)
  have he := ((hc.tendsto x).comp hl).dist hb
  rw [dist_self] at he
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge (hbad (s i)) hi

/-- Almost everywhere convergence of the coefficients, with common k < 1 and
support disk, implies compact convergence in both directions. -/
theorem continuous_dependence {η : ℕ → ℂ → ℂ} {f : ℕ → ℂ ≃ₜ ℂ}
    (hk : k < 1) (hd : Data μ k R) (hd' : ∀ i, Data (η i) k R)
    (he : ∀ᵐ z ∂volume, Tendsto (fun n => η n z) atTop (𝓝 (μ z)))
    (hg : ∀ i, ∃ s a b, 2 ≤ s ∧ Solution (η i) s (f i) a b)
    (hp : 2 ≤ p) (hH : Solution μ p H u v) :
    TendstoLocallyUniformly (fun n => ⇑(f n)) H atTop ∧
    TendstoLocallyUniformly (fun n => ⇑(f n).symm) H.symm atTop := by
  have hl := uniform_stability (f:=fun n => ⇑(f n)) hk hd hd' he hg hp hH
  obtain ⟨r,q,B,hq,hr,hu⟩ := solution_control hk R
  obtain ⟨M,hM⟩ := controlled_bound (p:=r) (R:=R) (B:=B) R hq
  obtain ⟨r',q',B',hq',hr',hu'⟩ := solution_control hk M
  have hi (n : ℕ) : Controlled r' M B' (f n).symm := by
    obtain ⟨s,a,b,hs,h⟩ := hg n
    obtain ⟨ν,_,hm,_,hb,hsub,_,_,_,_,ht,_,h'⟩ := h.reciprocal (hd' n) hk hs
    have hu'' := hsub.trans (hM (hu (hd' n) hs h)).image_subset
    exact hu' ⟨hm.aestronglyMeasurable,.of_forall hb,.of_forall
      fun _ hz => notMem_support.mp (mt (fun h => hu'' h) hz)⟩ ht.le h'
  refine ⟨hl, controlled_uniform hq' hi H.symm.continuous fun w => ?_⟩
  have hv := (tendstoLocallyUniformly_iff_forall_isCompact.mp hl
    {H.symm w} isCompact_singleton).tendsto_at (mem_singleton _)
  have ha := controlled_limit (f:=fun n => ⇑(f n).symm) hq' hi hv
  simpa using ha.const_sub (H.symm w)

end LeanLibrary.Beltrami

module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Shifts

/-! Boundary comparison by normal families. No local connectivity of K is assumed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

open LeanLibrary.ExteriorCluster
variable {K : Set ℂ} {a b : ℕ → ℂ} {y : ℂ}

theorem Exterior.rescale_family_bounded (E : Exterior K) (ha : Approach a) :
    TauCeti.IsLocallyBoundedOn (fun n => E.point ∘ rescaledArg (a n)) rightPlane := by
  obtain ⟨C,hC,hc⟩ := E.numerator_bound
  obtain ⟨B,hB,hb⟩ := depth_bounded ha
  apply TauCeti.isLocallyBoundedOn_def.mpr
  intro S hs hk
  obtain ⟨M,hm⟩ := compact_real_bound hk
  refine ⟨C * Real.exp (B*M),?_⟩
  intro n w hw
  obtain ⟨hd,he⟩ := arg_properties (ha.domain n) (hs hw)
  have hn := hc _ hd
  rw [E.identity hd,norm_mul,depth_radius hd,he,Real.exp_neg,inv_mul_eq_div] at hn
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hn).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul (hb n) (hm _ hw)
      (show 0 < w.re from hs hw).le hB)) hC.le)

theorem Exterior.cluster_frontier (E : Exterior K) (ha : Approach a)
    (hy : Tendsto (E.point ∘ a) atTop (𝓝 y)) : y ∈ frontier K := by
  have hn : y ∈ K := by
    by_contra h
    have hc := (E.coordA _ h).continuousAt.tendsto.comp hy
    have hl : Tendsto (fun n => ‖a n‖) atTop (𝓝 ‖E.coord y‖) :=
      hc.norm.congr' (.of_forall fun n => congrArg norm (E.out (ha.domain n)).2)
    have h1 : Tendsto (fun n => ‖a n‖) atTop (𝓝 1) := by
      have hh := (Real.continuous_exp.tendsto _).comp ha.limit.neg
      rw [neg_zero,Real.exp_zero] at hh
      exact hh.congr' (.of_forall fun n => (depth_radius (ha.domain n)).symm)
    exact (disk_lt (E.back h).1).ne (tendsto_nhds_unique hl h1)
  exact (mem_frontier_iff_notMem_interior hn).mpr (fun hi => by
    obtain ⟨n,h⟩ := (hy.eventually (isOpen_interior.mem_nhds hi)).exists
    exact (E.out (ha.domain n)).1 (interior_subset h))

theorem Exterior.extract (E : Exterior K) (ha : Approach a)
    {w : ℂ} (hw : w ∈ rightPlane) (hb : Tendsto b atTop (𝓝 w))
    (hy : Tendsto (fun n => E.point (rescaledArg (a n) (b n))) atTop (𝓝 y)) :
    ∃ s : ℕ → ℕ, Tendsto (fun n => E.point (a (s n))) atTop (𝓝 y) := by
  have hd (n : ℕ) : DifferentiableOn ℂ (E.point ∘ rescaledArg (a n)) rightPlane := by
    intro u hu
    have hc : AnalyticAt ℂ (rescaledArg (a n)) u :=
      (analyticAt_const (v := a n)).fun_mul
        (((analyticAt_const (v := (depth (a n) : ℂ))).fun_mul
          (analyticAt_const.fun_sub analyticAt_id)).cexp)
    exact (((E.pointA _ (arg_properties (ha.domain n) hu).1).comp hc).differentiableAt
      ).differentiableWithinAt
  obtain ⟨ho,hp,h1⟩ := right_properties
  obtain ⟨s,f,hs,hf,hl⟩ := TauCeti.montel ho hd (E.rescale_family_bounded ha)
  have hc : MapsTo f rightPlane (frontier K) := by
    intro u hu
    apply E.cluster_frontier (a := fun n => rescaledArg (a (s n)) u) _ (hl.tendsto_at hu)
    refine ⟨fun n => (arg_properties (ha.domain _) hu).1,?_⟩
    have hm := (ha.limit.comp hs.tendsto_atTop).mul_const u.re
    rw [zero_mul] at hm
    exact hm.congr' (.of_forall fun n => (arg_properties (ha.domain _) hu).2.symm)
  have hs' := constant_on_boundary ((Complex.analyticOnNhd_iff_differentiableOn ho).mpr hf)
    ho hp h1 hc (interior_frontier E.compact.isClosed) w hw
  have he := hl.tendsto_comp (hf.continuousOn w hw) hw
    (show Tendsto (b ∘ s) atTop (𝓝[rightPlane] w) by
      rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hw)]; exact hb.comp hs.tendsto_atTop)
  have eq : f w = y := tendsto_nhds_unique he (hy.comp hs.tendsto_atTop)
  rw [hs'] at eq
  refine ⟨s,?_⟩
  rw [← eq]
  simpa only [comp_apply,rescaledArg,sub_self,mul_zero,Complex.exp_zero,mul_one]
    using hl.tendsto_at h1

theorem Exterior.remove_shift (E : Exterior K) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {z w : ι → ℂ} {S : Set ℂ}
    (hs : IsCompact S) (hi : S ⊆ rightPlane)
    (h : ∀ᶠ i in l, z i ∈ puncturedBall ∧ w i ∈ S)
    (h0 : Tendsto (fun i => depth (z i)) l (𝓝 0))
    (hy : Tendsto (fun i => E.point (rescaledArg (z i) (w i))) l (𝓝 y)) :
    Tendsto (fun i => E.point (z i)) l (𝓝 y) := by
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually h)
  let t (n : ℕ) := n + N
  have ht : Tendsto t atTop atTop := tendsto_add_atTop_nat N
  obtain ⟨v,hv,s,hm,hb⟩ := hs.tendsto_subseq
    (x := fun n => w (r (t n))) (fun n => (hN _ (Nat.le_add_left N n)).2)
  have hlim := hr.comp (ht.comp hm.tendsto_atTop)
  have ha : Approach (z ∘ (r ∘ (t ∘ s))) :=
    ⟨fun n => (hN _ (Nat.le_add_left N (s n))).1,h0.comp hlim⟩
  obtain ⟨p,hp⟩ := E.extract ha (hi hv) hb (hy.comp hlim)
  exact ⟨t ∘ (s ∘ p),hp⟩

end LeanLibrary.HybridRigidity

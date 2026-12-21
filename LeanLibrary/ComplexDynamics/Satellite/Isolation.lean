module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem exists_window {f : Family} {q : ℕ} {c : ℂ}
    (ha : ∀ i ≤ q, AnalyticAt ℂ (step f i) (0, c))
    (ho : analyticOrderAt (gap (f 0) q) c = ↑(q + 1)) :
    ∃ R : ℝ, Window f q c R := by
  -- BEGIN PROOF
  have hregular : ∀ᶠ z in 𝓝 c, ∀ i ≤ q, AnalyticAt ℂ (step f i) (0, z) := by
    apply (eventually_all_finite (Set.finite_Iic q)).mpr
    intro i hi
    have hc : ContinuousAt (fun z : ℂ ↦ ((0 : ℂ), z)) c :=
      continuousAt_const.prodMk continuousAt_id
    exact hc.tendsto.eventually
      ((isOpen_analyticAt ℂ (step f i)).eventually_mem (ha i hi))
  have hgap : AnalyticAt ℂ (gap (f 0) q) c := gap_analytic (ha q le_rfl).curry_right
  have hpunctured : ∀ᶠ z in 𝓝[≠] c, gap (f 0) q z ≠ 0 := by
    refine hgap.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun hzero ↦ ?_)
    exact ENat.natCast_ne_top (q + 1) (ho.symm.trans (analyticOrderAt_eq_top.mpr hzero))
  have honly : ∀ᶠ z in 𝓝 c, gap (f 0) q z = 0 → z = c := by
    filter_upwards [eventually_nhdsWithin_iff.mp hpunctured] with z hz hzero
    by_contra hne
    exact hz hne hzero
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hregular.and honly)
  exact ⟨R, hR, fun i hi z hz ↦ (hball hz).1 i hi, fun z hz ↦ (hball hz).2⟩
  -- END PROOF

end LeanLibrary.Satellite

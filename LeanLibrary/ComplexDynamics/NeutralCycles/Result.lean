module

public import LeanLibrary.ComplexDynamics.NeutralCycles.DoublePush
public import LeanLibrary.ComplexDynamics.NeutralCycles.SimplePush
public import LeanLibrary.ComplexDynamics.NeutralCycles.SimpleSum
public import LeanLibrary.ComplexDynamics.NeutralCycles.LinearCombination
public import LeanLibrary.ComplexDynamics.NeutralCycles.SingleSupport
public import LeanLibrary.ComplexDynamics.NeutralCycles.SumAnalytic

public section
noncomputable section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

variable {p q : ℕ} {a b c A B : ℂ} {H G : ℂ → ℂ}
  {P Q : Set ℂ} {D E : ℝ → ℝ → Set ℂ}

theorem defect_ne_zero (h : Witness c a P D H A) : A ≠ 0 := by
  intro he
  have hi : Invariant c P H := by
    intro w hw hy
    simpa only [he, zero_div, sub_zero] using h.push w hw hy
  exact contraction h.cuts h.analytic.continuousOn
    (principal_support h.cuts.finite h.analytic h.pole) h.growth hi

/-- Cancellation would preserve the normalized principal part at a. -/
theorem witness_intersection (h : Witness c a P D H A) (k : Witness c b Q E G B) :
    a ∈ Q := by
  by_contra hn
  let t := -A/B
  have ha := sum_analytic t h.analytic k.analytic
  have hf := h.cuts.finite.union k.cuts.finite
  have hu : UnboundedSupport (fun w => H w + t * G w) := by
    rcases h.pole with hs | hd
    · exact support_of_residue hf ha (sum_residue hs (k.analytic a hn).continuousAt)
    · exact sum_support h.cuts.finite k.cuts.finite hn h.analytic k.analytic hd t
  have hg : Growth (jointCut D E) (fun w => H w + t * G w) := by
    simpa only [one_mul] using growth_sum h.growth k.growth 1 t
  exact contraction (combine h.cuts k.cuts) ha.continuousOn hu hg
    (cancel_normalized h.push k.push (defect_ne_zero k))

/-- Use a simple pole at multiplier one and a double pole otherwise. -/
theorem cycle_witness (hp : 0 < p) (he : minimalPeriod (quadraticMap c) a = p)
    (hn : deriv ((quadraticMap c)^[p]) a ≠ 0) (hm : ‖deriv ((quadraticMap c)^[p]) a‖ ≤ 1) :
    ∃ (H : ℂ → ℂ) (A : ℂ), Witness c a (orbitSet c a p) (orbitCut c a p) H A := by
  let z := fun i : ℕ => (quadraticMap c)^[i] a
  let d := fun i : ℕ => deriv ((quadraticMap c)^[i]) a
  have h : Cycle c p z d := cycle_data hp he hn
  have hc := cycle_family h hm
  by_cases hv : d p = 1
  · have hk : Marking c p z := make_marking hp he (Or.inr hv)
    obtain ⟨u, hu⟩ := weights_exist hk
    exact ⟨simpleForm p z u, _, hc, simple_analytic p z u, simple_cycle_growth h u,
      Or.inl (simple_residue hp h.first hu.start), simple_defect hk hu⟩
  · obtain ⟨u, hu⟩ := adjoint_exists h hv
    exact ⟨form p z u, _, hc, form_analytic p z u, growth_double h u,
      Or.inr (double_pole u hp h.first), double_defect h hu⟩

theorem common_orbit (hp : 0 < p) (hq : 0 < q)
    (ha : minimalPeriod (quadraticMap c) a = p) (hb : minimalPeriod (quadraticMap c) b = q)
    (h0 : deriv ((quadraticMap c)^[p]) a ≠ 0) (k0 : deriv ((quadraticMap c)^[q]) b ≠ 0)
    (hm : ‖deriv ((quadraticMap c)^[p]) a‖ ≤ 1) (km : ‖deriv ((quadraticMap c)^[q]) b‖ ≤ 1) :
    ∃ j < q, a = (quadraticMap c)^[j] b := by
  obtain ⟨_,_,h⟩ := cycle_witness hp ha h0 hm
  obtain ⟨_,_,k⟩ := cycle_witness hq hb k0 km
  obtain ⟨j,hj,hja⟩ := witness_intersection h k
  exact ⟨j, Finset.mem_range.mp hj, hja.symm⟩

theorem neutral_orbit (hp : 0 < p) (hq : 0 < q)
    (ha : minimalPeriod (quadraticMap c) a = p) (hb : minimalPeriod (quadraticMap c) b = q)
    (hm : ‖deriv ((quadraticMap c)^[p]) a‖ = 1) (km : ‖deriv ((quadraticMap c)^[q]) b‖ = 1) :
    ∃ j < q, a = (quadraticMap c)^[j] b :=
  common_orbit hp hq ha hb (norm_pos_iff.mp (by rw [hm]; exact zero_lt_one))
    (norm_pos_iff.mp (by rw [km]; exact zero_lt_one)) hm.le km.le

end LeanLibrary.NeutralCycles

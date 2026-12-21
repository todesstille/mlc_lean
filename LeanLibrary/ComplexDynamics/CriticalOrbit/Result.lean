module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Start
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Iterate
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Rate
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Limit
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Uniform
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Shift
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Orbit
public import LeanLibrary.ComplexDynamics.CriticalOrbit.NoCritical
public import LeanLibrary.ComplexDynamics.CriticalOrbit.NoZero
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Distinct

public section
noncomputable section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

variable {h φ : ℂ → ℂ}

theorem post_estimate (hh : h ∈ analyticClass) (n : ℕ) :
    post h n ∈ petal ∧ 27/2 + n ≤ height (post h n) ∧ ‖post h n‖ ≤ rate n := by
  have hi := petal_invariant hh
  obtain ⟨ψ,hψ,hf⟩ := hh
  have hw : criticalValue ∈ petal := value_height.ge
  obtain ⟨hm,ht⟩ := height_iterate hw hi (fun _ hu => (advance hψ hf hu).2) n
  rw [value_height] at ht
  exact ⟨hm,ht,height_to_rate ht⟩

theorem uniform_postcritical :
    TendstoUniformlyOn (fun n h => post h n) (fun _ => 0) atTop analyticClass :=
  uniform_limit rate_limit (fun n _ hh => (post_estimate hh n).2.2)

theorem post_regular (r : Represents h φ) (n : ℕ) :
    post h n ≠ 0 ∧ post h n ∈ φ '' domainV ∧ AnalyticAt ℂ h (post h n) ∧
      deriv h (post h n) ≠ 0 :=
  nonzero_petal r (point_outside r value_height)
    (post_estimate (h := h) ⟨φ,r.normal,r.equation⟩ n).1

theorem infinite_orbit (r : Represents h φ) : Injective (post h) :=
  post_injective (fun n => (post_estimate (h := h) ⟨φ,r.normal,r.equation⟩ n).1)
    (fun _ hu => (advance r.normal r.equation hu).2)

theorem critical_orbit_domain (r : Represents h φ) (n : ℕ) :
    h^[n] (criticalPoint φ) ∈ φ '' domainV := by
  cases n with
  | zero => exact (simple_critical r).1
  | succ n =>
    rw [critical_shift r n]
    exact (post_regular r n).2.1

theorem critical_rate (r : Represents h φ) (n : ℕ) :
    ‖h^[n+1] (criticalPoint φ)‖ ≤ 4 / (27 + 2*(n : ℝ)) := by
  rw [critical_shift r n]
  exact (post_estimate (h := h) ⟨φ,r.normal,r.equation⟩ n).2.2

/-- Cheraghi–Shishikura, Lemma 3.10(a), with a specified normalizer. -/
theorem lemma_3_10_a (r : Represents h φ) :
    Tendsto (fun n : ℕ => h^[n] (criticalPoint φ)) atTop (𝓝 0) :=
  orbit_limit (critical_shift r) rate_limit
    (fun n => (post_estimate (h := h) ⟨φ,r.normal,r.equation⟩ n).2.2)

theorem both_parts (r : Represents h φ) :
    Tendsto (fun n : ℕ => h^[n] (criticalPoint φ)) atTop (𝓝 0) ∧
    2 ≤ ‖deriv (deriv h) 0‖ ∧ ‖deriv (deriv h) 0‖ ≤ 7 :=
  ⟨lemma_3_10_a r,lemma_3_10 h ⟨φ,r.normal,r.equation⟩⟩

end LeanLibrary.CriticalOrbit

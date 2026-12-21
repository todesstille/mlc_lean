module

public import LeanLibrary.ComplexDynamics.QuadraticContact.ParameterPolynomial

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem avoid_root (P : Polynomial ℂ) (hp : P ≠ 0) (c : ℂ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P.eval (c + t) ≠ 0 := by
  -- BEGIN PROOF
  classical
  let S := P.roots.toFinset.erase c
  have hc : c ∈ (S : Set ℂ)ᶜ := by simp [S]
  have havoid : ∀ᶠ z in 𝓝 c, z ∈ (S : Set ℂ)ᶜ :=
    S.isClosed.isOpen_compl.eventually_mem hc
  have htend : Tendsto (fun t : ℂ ↦ c + t) (𝓝 0) (𝓝 c) := by
    have hcont : ContinuousAt (fun t : ℂ ↦ c + t) 0 :=
      continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hcont.tendsto
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [(htend.eventually havoid).filter_mono nhdsWithin_le_nhds, hne] with t ht ht0
  intro hroot
  have htc : c + t ≠ c := by
    intro heq
    exact ht0 (add_left_cancel (heq.trans (add_zero c).symm))
  exact ht (Finset.mem_erase.mpr ⟨htc, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)⟩)
  -- END PROOF

end LeanLibrary.QuadraticContact

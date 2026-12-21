module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem visits_bounded {c a : ℂ} {m : ℕ} {S : Set ℂ}
    (hm : 0 < m)
    (hl : ∀ z ∈ S, Tendsto (fun n : ℕ => (quadraticMap c)^[m * n] z) atTop (𝓝 a)) :
    ∀ z ∈ visits (quadraticMap c) S, ‖z‖ ≤ max ‖c‖ 2 := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨k, hk⟩ := hz
  by_contra! hlarge
  have hindices : Tendsto (fun n : ℕ => m * n + k) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hm).trans (Nat.le_add_right _ _))
      tendsto_id
  have hescape : Tendsto (fun n : ℕ => ‖(quadraticMap c)^[m * n + k] z‖) atTop atTop :=
    (Complex.tendsto_norm_iterate_quadraticMap_atTop hlarge).comp hindices
  have hlimit : Tendsto (fun n : ℕ => ‖(quadraticMap c)^[m * n + k] z‖) atTop (𝓝 ‖a‖) := by
    simpa only [Function.iterate_add_apply] using (hl _ hk).norm
  exact not_tendsto_nhds_of_tendsto_atTop hescape _ hlimit
  -- END PROOF

end LeanLibrary.QuadraticContact

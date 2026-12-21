module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem gap_order {g : ℂ → ℂ} {a : ℂ} {p q : ℕ}
    (ht : Dynamics.HasParabolicPetalNumber (g^[p * q]) a q) :
    analyticOrderAt (Satellite.gap (g^[p]) q) a = ↑(q + 1) := by
  -- BEGIN PROOF
  have hgap : Satellite.gap (g^[p]) q = -(fun z ↦ g^[p * q] z - z) := by
    funext z
    rw [Satellite.gap, Pi.neg_apply, neg_sub, Function.iterate_mul]
  rw [hgap, analyticOrderAt_neg]
  exact ht.analyticOrderAt_sub_eq
  -- END PROOF

end LeanLibrary.QuadraticContact

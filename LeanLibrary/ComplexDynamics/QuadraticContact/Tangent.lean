module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem tangent_return {c a : ℂ} {p q : ℕ}
    (ha : (quadraticMap c)^[p] a = a)
    (hu : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q) :
    Dynamics.IsTangentToIdentityAt ((quadraticMap c)^[p * q]) a := by
  -- BEGIN PROOF
  rw [Dynamics.isTangentToIdentityAt_iff]
  refine ⟨((differentiable_quadraticMap c).iterate (p * q)).analyticAt a, ?_, ?_⟩
  · rw [iterate_mul]
    exact (show IsFixedPt ((quadraticMap c)^[p]) a from ha).iterate q
  · rw [iterate_mul]
    have hd := ((differentiable_quadraticMap c).iterate p a).hasDerivAt
    exact (HasDerivAt.iterate a hd ha q).deriv.trans hu.pow_eq_one
  -- END PROOF

end LeanLibrary.QuadraticContact

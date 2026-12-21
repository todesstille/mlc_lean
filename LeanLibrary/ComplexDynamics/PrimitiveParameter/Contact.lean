module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem primitive_order {c a : ℂ} {p : ℕ} (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hd : deriv ((quadraticMap c)^[p]) a = 1) :
    analyticOrderAt (fun z => z - family c p 0 z) a = 2 := by
  -- BEGIN PROOF
  have hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) 1 :=
    IsPrimitiveRoot.one_right_iff.mpr hd
  have horder := quadratic_contact_order hp Nat.zero_lt_one hper hr
  have heq : Satellite.gap ((quadraticMap c)^[p]) 1 = (fun z => z - family c p 0 z) := by
    funext z
    rw [Satellite.gap, family, add_zero, Function.iterate_one]
  simpa [heq] using horder
  -- END PROOF

end LeanLibrary.PrimitiveParameter

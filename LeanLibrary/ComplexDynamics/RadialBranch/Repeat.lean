module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem repeat_mark {p q : ℕ} {d y l t : ℂ} (hp : 0 < p) (hr : IsPrimitiveRoot l q)
    (hm : minimalPeriod (quadraticMap d) y = p)
    (hv : value p (d,y) = radiusPath l t) :
    (quadraticMap d)^[p*q] y = y ∧ deriv ((quadraticMap d)^[p*q]) y = (1+t)^q := by
  -- BEGIN PROOF
  have hf : (quadraticMap d)^[p] y = y := by
    rw [← hm]
    exact iterate_minimalPeriod
  obtain ⟨hfix, hval⟩ := period_power hp (dvd_mul_right p q) hf
  refine ⟨hfix, ?_⟩
  change value (p * q) (d, y) = (1 + t) ^ q
  rw [hval, Nat.mul_div_cancel_left _ hp, hv, radiusPath, mul_pow, hr.pow_eq_one, one_mul]
  -- END PROOF

end LeanLibrary.RadialBranch

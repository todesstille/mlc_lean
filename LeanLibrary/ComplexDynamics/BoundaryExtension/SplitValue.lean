module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem split_value {d q : ℕ} {c z a y m : ℂ} {R : ℝ} (hd : 0 < d) (hq : 1 < q)
    (hs : Satellite.Split ((quadraticMap c)^[d]) q z R a m)
    (hy : y ∈ closedBall z R) (he : minimalPeriod (quadraticMap c) y = d*q) :
    value (d*q) (c,y) = m := by
  -- BEGIN PROOF
  have hret : ((quadraticMap c)^[d])^[q] y = y := by
    rw [← Function.iterate_mul, ← he]
    exact iterate_minimalPeriod
  obtain ⟨b, _, _, hroots, hvalue⟩ := hs.cycle
  rcases (hroots y hy).mp hret with hya | hcycle
  · have hpt : IsPeriodicPt (quadraticMap c) d y := hya.symm ▸ hs.fixed
    have hle := hpt.minimalPeriod_le hd
    rw [he] at hle
    exact ((lt_mul_of_one_lt_right hd hq).not_ge hle).elim
  · change deriv ((quadraticMap c)^[d*q]) y = m
    rw [Function.iterate_mul]
    exact hvalue y hcycle
  -- END PROOF

end LeanLibrary.BoundaryExtension

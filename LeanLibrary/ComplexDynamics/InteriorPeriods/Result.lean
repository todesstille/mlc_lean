module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Holomorphic
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Bound
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Montel
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Attraction
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Multiple
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Uniqueness
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Identity
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Divisor
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Frontier
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Ball

public section
noncomputable section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

variable {p q m : ℕ} {a b c : ℂ} {U : Set ℂ} {g : ℂ → ℂ}

theorem montel_sample (ho : IsOpen U) (hu : U ⊆ mandelbrotSet) (m : ℕ) :
    ∃ g, LimitOn U m g := by
  apply sample_limit ho _ (sample_bound hu m)
  intro i
  exact iterate_analytic (g := fun _ => 0) (fun _ _ => analyticAt_const) (m*i)

theorem exact_at (hm : 0 < m) (hd : p ∣ m) (h : LimitOn U m g)
    (hc : c ∈ U) (he : c ∈ locus p) : minimalPeriod (quadraticMap c) (g c) = p := by
  obtain ⟨z,hz,ht⟩ := critical_limit he
  exact sample_period h hc ⟨z,hz,fun _ hφ => subsample hm hd hφ ht⟩

theorem return_on_domain (ho : IsOpen U) (hu : IsPreconnected U)
    (hm : 0 < m) (hd : p ∣ m) (h : LimitOn U m g)
    (ha : a ∈ U) (he : a ∈ locus p) : ReturnsOn p g U := by
  apply continue_return hu ha h.1 (iterate_analytic h.1 p)
  filter_upwards [ho.mem_nhds ha, (locus_open p).mem_nhds he] with c hc hk
  exact exact_at hm hd h hc hk

/-- A connected open subset of M cannot meet two attracting periods.
No assumption of density of hyperbolicity is needed. -/
theorem period_rigidity_inside (ho : IsOpen U) (hu : IsPreconnected U) (hs : U ⊆ mandelbrotSet)
    (ha : a ∈ U) (he : a ∈ locus p) (hb : b ∈ U) (hf : b ∈ locus q) : p = q := by
  have hp : 0 < p := by obtain ⟨_,h⟩ := he; exact h.pos
  have hq : 0 < q := by obtain ⟨_,h⟩ := hf; exact h.pos
  have hm := Nat.mul_pos hp hq
  have hd : p ∣ p*q := dvd_mul_right p q
  have hd' : q ∣ p*q := dvd_mul_left q p
  obtain ⟨f,h⟩ := montel_sample ho hs (p*q)
  exact Nat.dvd_antisymm
    (return_divisor (return_on_domain ho hu hm hd' h hb hf) ha (exact_at hm hd h ha he))
    (return_divisor (return_on_domain ho hu hm hd h ha he) hb (exact_at hm hd' h hb hf))

theorem contact_on_frontier (hne : p ≠ q) (ht : Touch p q a b c) :
    c ∈ frontier mandelbrotSet := by
  apply distinct_periods_boundary hne ht
  intro U ho hu hs hc
  exact interior_contact_impossible ho hc ht
    (fun _ hx ha _ hy hb => period_rigidity_inside ho hu hs hx ha hy hb)

end LeanLibrary.InteriorPeriods

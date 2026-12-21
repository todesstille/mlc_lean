module

public import LeanLibrary.ComplexDynamics.PeriodicLanding.Subsequence
public import LeanLibrary.ComplexDynamics.PeriodicLanding.Gap
public import LeanLibrary.ComplexDynamics.PeriodicLanding.Isometry
public import LeanLibrary.ComplexDynamics.PeriodicLanding.Convergence
public import LeanLibrary.ComplexDynamics.PeriodicLanding.Equality
public import LeanLibrary.ComplexDynamics.PeriodicLanding.Boundary
public import LeanLibrary.ComplexDynamics.PeriodicLanding.Period

public section
noncomputable section

namespace LeanLibrary.PeriodicLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk
open LeanLibrary.RayOmission
open LeanLibrary.RayReturn
open LeanLibrary.MultiplierComparison

variable {g : ℂ → ℂ} {C : ℝ} {b c u x : ℂ} {p : ℕ}

theorem unit_rigidity (hb : ‖b‖ = 1)
    (he : ∀ m : ℕ, 2 ≤ m → ‖b - 1‖ ≤ C * ‖b^m - 1‖) : b = 1 := by
  obtain ⟨s,hs,y,hl⟩ := even_power_limit hb
  apply zero_gap_force (C := C) (gap_limit hl)
  intro n
  obtain ⟨hm,hk⟩ := even_gap hs n
  rw [← power_gap hb hk]
  exact he _ hm

theorem snail_for_ray (h : ExteriorChart c g) (hu : ‖u‖ = 1)
    (hp : 0 < p) (he : squareIter p u = u) (hx : Lands g u x) :
    1 < ‖deriv ((quadraticMap c)^[p]) x‖ ∨ deriv ((quadraticMap c)^[p]) x = 1 := by
  have hf := endpoint_fixed h.toExternalSeries hu he hx
  have hn := neutral_or_repelling hp hf (landing_julia h.toExternalSeries hu hx)
  rcases hn.eq_or_lt with heq | hlt
  · exact Or.inr (unit_rigidity heq.symm (fun _ hm => multiple_comparison h hu hp he hx hm))
  · exact Or.inl hlt

theorem periodic_landing (h : ExteriorChart c g) (hu : ‖u‖ = 1)
    (hp : 0 < p) (he : squareIter p u = u) :
    ∃ x ∈ Dynamics.juliaSet (quadraticMap c), Lands g u x ∧
      IsPeriodicPt (quadraticMap c) p x ∧ minimalPeriod (quadraticMap c) x ∣ p ∧
      (1 < ‖deriv ((quadraticMap c)^[p]) x‖ ∨ deriv ((quadraticMap c)^[p]) x = 1) := by
  have he' : squareIter 0 u = squareIter p u := by simp [he,show squareIter 0 u = u by simp [squareIter]]
  obtain ⟨z,_,hz,_⟩ := eventual_ray_lands h.toExternalSeries hu hp he'
  have hf := endpoint_fixed h.toExternalSeries hu he hz
  exact ⟨z,landing_julia h.toExternalSeries hu hz,hz,hf,(physical_period hp hf).2,
    snail_for_ray h hu hp he hz⟩

end LeanLibrary.PeriodicLanding

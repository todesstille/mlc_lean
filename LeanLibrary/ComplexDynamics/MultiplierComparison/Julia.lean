module

public import LeanLibrary.ComplexDynamics.MultiplierComparison.Defs

public section

namespace LeanLibrary.MultiplierComparison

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

theorem neutral_or_repelling {c x : ℂ} {p : ℕ} (hp : 0 < p) (hx : IsPeriodicPt (quadraticMap c) p x)
    (hj : x ∈ Dynamics.juliaSet (quadraticMap c)) :
    1 ≤ ‖deriv ((quadraticMap c)^[p]) x‖ := by
  -- BEGIN PROOF
  by_contra hn
  have hd := differentiable_quadraticMap c
  have ha : Dynamics.IsAttractingPeriodicPt (quadraticMap c) p x :=
    ⟨hp, hx, (hd.iterate p).differentiableAt, lt_of_not_ge hn⟩
  exact (Dynamics.mem_juliaSet_iff.mp hj)
    (Dynamics.IsAttractingPeriodicPt.cycleAttractingBasin_subset_fatouSet hd ha
      (Dynamics.mem_cycleAttractingBasin_of_isPeriodicPt hp hx))
  -- END PROOF

end LeanLibrary.MultiplierComparison

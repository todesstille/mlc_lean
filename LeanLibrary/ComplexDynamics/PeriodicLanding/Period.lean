module

public import LeanLibrary.ComplexDynamics.PeriodicLanding.Defs

public section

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

theorem physical_period {c x : ℂ} {p : ℕ} (hp : 0 < p) (hx : IsPeriodicPt (quadraticMap c) p x) :
    0 < minimalPeriod (quadraticMap c) x ∧ minimalPeriod (quadraticMap c) x ∣ p := by
  -- BEGIN PROOF
  exact ⟨IsPeriodicPt.minimalPeriod_pos hp hx, hx.minimalPeriod_dvd⟩
  -- END PROOF

end LeanLibrary.PeriodicLanding

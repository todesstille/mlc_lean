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

theorem gap_limit {b x : ℂ} {s : ℕ → ℕ}
    (hl : Tendsto (fun n => b^(2*s n)) atTop (𝓝 x)) :
    Tendsto (fun n => ‖b^(2*s (n+1)) - b^(2*s n)‖) atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hs := (tendsto_add_atTop_iff_nat (f := fun n ↦ b ^ (2 * s n)) 1).mpr hl
  simpa only [sub_self, norm_zero] using (hs.sub hl).norm
  -- END PROOF

end LeanLibrary.PeriodicLanding

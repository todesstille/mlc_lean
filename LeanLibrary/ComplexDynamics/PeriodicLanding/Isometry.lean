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

theorem power_gap {b : ℂ} {i j k : ℕ} (hb : ‖b‖ = 1) (he : k + i = j) :
    ‖b^k - 1‖ = ‖b^j - b^i‖ := by
  -- BEGIN PROOF
  calc
    ‖b ^ k - 1‖ = ‖(b ^ k - 1) * b ^ i‖ := by rw [norm_mul, norm_pow, hb, one_pow, mul_one]
    _ = ‖b ^ j - b ^ i‖ := by rw [← he, pow_add, sub_mul, one_mul]
  -- END PROOF

end LeanLibrary.PeriodicLanding

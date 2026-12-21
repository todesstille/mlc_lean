module

public import LeanLibrary.ComplexDynamics.CompactAccess.Defs

public section

namespace LeanLibrary.CompactAccess

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle

theorem near_sum {u v : ℂ} (hu : ‖u‖ = 1) (hd : dist u v < 1/2) :
    3/2 < ‖u+v‖ := by
  -- BEGIN PROOF
  have he : u + v + (u - v) = 2 * u := by ring
  have hn := norm_add_le (u + v) (u - v)
  rw [he, norm_mul, hu, mul_one] at hn
  norm_num at hn
  rw [dist_eq_norm] at hd
  linarith
  -- END PROOF

end LeanLibrary.CompactAccess

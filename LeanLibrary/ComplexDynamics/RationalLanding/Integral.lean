module

public import LeanLibrary.ComplexDynamics.RationalLanding.Defs

public section

namespace LeanLibrary.RationalLanding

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

theorem direction_integer (a : ℤ) : direction (a : ℝ) = 1 := by
  -- BEGIN PROOF
  simpa only [direction, Complex.ofReal_intCast, Int.cast_neg] using
    Complex.exp_int_mul_two_pi_mul_I (-a)
  -- END PROOF

end LeanLibrary.RationalLanding

module

public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Defs

public section

namespace LeanLibrary.DistinctLandingDensity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.RayAccumulation LeanLibrary.PrimaryRayPeriod

theorem opposite_after {q r : ℝ} {n : ℕ} (he : (2:ℝ)^n * r = 2^n * q + 1/2)
    (hh : ∀ t, direction (t+1/2) = -direction t) :
    squareIter n (direction r) = -squareIter n (direction q) := by
  -- BEGIN PROOF
  have hs (t : ℝ) : direction ((2 : ℝ)^n * t) = squareIter n (direction t) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, squareIter] using direction_mul t (2^n)
  rw [← hs r, ← hs q, he, hh]
  -- END PROOF

end LeanLibrary.DistinctLandingDensity

module

public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Defs

public section

namespace LeanLibrary.PrimaryRayPeriod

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess

theorem return_divisible {c a u b : ℂ} {p k : ℕ} (hc : c ∈ mandelbrotSet) (hb : IsPrimitiveRoot b p)
    (hn : ‖b‖ = 1) (hu : periodicDirection k u) (hk : 0 < k)
    (hd : deriv ((quadraticMap c)^[k]) a = b^k) (hl : landsAt c u a) :
    p ∣ k := by
  -- BEGIN PROOF
  have hs := snail_for_ray (chosen_chart hc) hu.1 hk hu.2 hl
  rw [hd, norm_pow, hn, one_pow] at hs
  rcases hs with hs | he
  · exact (lt_irrefl 1 hs).elim
  · exact hb.dvd_of_pow_eq_one k he
  -- END PROOF

end LeanLibrary.PrimaryRayPeriod

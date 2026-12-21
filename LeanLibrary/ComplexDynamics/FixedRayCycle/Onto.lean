module

public import LeanLibrary.ComplexDynamics.FixedRayCycle.Defs

public section

namespace LeanLibrary.FixedRayCycle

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
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay
open LeanLibrary.RayKernel
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity
open LeanLibrary.SemicircleLift
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle

theorem orbit_onto {p : ℕ} {u : ℂ} (hp : 0 < p) (hu : periodicDirection p u) :
    squareOnto (angularOrbit p u) := by
  -- BEGIN PROOF
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i < p := hi
  cases i with
  | zero =>
      have he : p - 1 + 1 = p := by omega
      refine ⟨squareIter (p - 1) u, ⟨p - 1, show p - 1 < p by omega, rfl⟩, ?_⟩
      change (squareIter (p - 1) u) ^ 2 = squareIter 0 u
      rw [← square_succ, he, hu.2]
      simp [squareIter]
  | succ i =>
      refine ⟨squareIter i u, ⟨i, show i < p by omega, rfl⟩, ?_⟩
      exact (square_succ i u).symm
  -- END PROOF

end LeanLibrary.FixedRayCycle

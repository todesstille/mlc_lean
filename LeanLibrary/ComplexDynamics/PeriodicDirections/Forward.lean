module

public import LeanLibrary.ComplexDynamics.PeriodicDirections.Defs

public section

namespace LeanLibrary.PeriodicDirections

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

theorem iterated_direction {u : ℂ} {p : ℕ} (hu : periodicDirection p u) (k : ℕ) :
    periodicDirection p (squareIter k u) := by
  -- BEGIN PROOF
  refine ⟨power_direction_norm hu.1 k, ?_⟩
  have he : u ^ ((2 : ℕ) ^ p) = u := hu.2
  change (u ^ ((2 : ℕ) ^ k)) ^ ((2 : ℕ) ^ p) = u ^ ((2 : ℕ) ^ k)
  rw [← pow_mul, mul_comm ((2 : ℕ) ^ k), pow_mul, he]
  -- END PROOF

end LeanLibrary.PeriodicDirections

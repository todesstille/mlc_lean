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

theorem power_injective {u v : ℂ} {p k : ℕ} (hk : k ≤ p)
    (hu : periodicDirection p u) (hv : periodicDirection p v)
    (ha : ∀ a : ℂ, squareIter ((p-k)+k) a = squareIter (p-k) (squareIter k a))
    (he : squareIter k u = squareIter k v) : u = v := by
  -- BEGIN PROOF
  have h := congrArg (squareIter (p - k)) he
  rw [← ha u, ← ha v, Nat.sub_add_cancel hk, hu.2, hv.2] at h
  exact h
  -- END PROOF

end LeanLibrary.PeriodicDirections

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

theorem power_direction {p : ℕ} {u : ℂ} (hu : ‖u‖ = 1) :
    squareIter p u = u ↔ u^((2 : ℕ)^p-1) = 1 := by
  -- BEGIN PROOF
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have he : (2 : ℕ)^p - 1 + 1 = 2^p :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) p))
  have hs : squareIter p u = u^((2 : ℕ)^p - 1) * u := by
    rw [squareIter, ← pow_succ, he]
  rw [hs]
  exact ⟨fun h => mul_right_cancel₀ hu' (h.trans (one_mul u).symm),
    fun h => by rw [h, one_mul]⟩
  -- END PROOF

end LeanLibrary.PeriodicDirections

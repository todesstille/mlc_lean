module

public import LeanLibrary.ComplexDynamics.RayBarrier.Defs

public section

namespace LeanLibrary.RayBarrier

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

theorem time_reaches {D t : ℝ} (hd : 1 < D) (ht : 0 < t) (s : ℝ) :
    ∃ n : ℕ, s ≤ D^n*t := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / t) hd
  exact ⟨n, ((div_lt_iff₀ ht).mp hn).le⟩
  -- END PROOF

end LeanLibrary.RayBarrier

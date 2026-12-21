module

public import LeanLibrary.ComplexDynamics.ExteriorStability.Defs

public section

namespace LeanLibrary.ExteriorStability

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

theorem family_bound {b : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    (h : ∀ n, ExternalSeries (b n) (F n)) (hf : SeriesLimit F s f) :
    ∀ z ∈ unitBall, ‖f z‖ ≤ 4 := by
  -- BEGIN PROOF
  intro z hz
  exact le_of_tendsto' (hf.limit.tendsto_at hz).norm fun n => (h (s n)).bound z hz
  -- END PROOF

end LeanLibrary.ExteriorStability

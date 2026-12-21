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

theorem family_origin {b : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    (h : ∀ n, ExternalSeries (b n) (F n)) (hf : SeriesLimit F s f) : f 0 = 1 := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have ht := hf.limit.tendsto_at hz
  have he : (fun n => F (s n) 0) = fun _ : ℕ => (1 : ℂ) :=
    funext fun n => (h (s n)).normalized
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds
  -- END PROOF

end LeanLibrary.ExteriorStability

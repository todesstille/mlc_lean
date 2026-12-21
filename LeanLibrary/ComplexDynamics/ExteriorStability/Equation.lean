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

theorem family_equation {b : ℕ → ℂ} {c : ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    (hb : Tendsto b atTop (𝓝 c)) (h : ∀ n, ExternalSeries (b n) (F n)) (hf : SeriesLimit F s f) :
    ∀ z ∈ unitBall, f z ^ 2 = f (z^2) - c*z^2 := by
  -- BEGIN PROOF
  intro z hz
  have hl := (hf.limit.tendsto_at hz).pow 2
  have hp := hb.comp hf.increasing.tendsto_atTop
  have hr := (hf.limit.tendsto_at (disk_square hz)).sub (hp.mul_const (z ^ 2))
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  exact Eventually.of_forall (fun n ↦ ((h (s n)).equation z hz).symm)
  -- END PROOF

end LeanLibrary.ExteriorStability

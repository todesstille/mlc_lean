module

public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Defs

public section

namespace LeanLibrary.ZeroRayLanding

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
open LeanLibrary.RayQuadrant
open LeanLibrary.PeriodicLanding
open LeanLibrary.RayReturn

theorem strict_signs {g : ℂ → ℂ} {c : ℂ} (h : ExternalSeries c g) (hc : 0 < c.im)
    (hs : radiusSigns g) (s : ℝ) (hz : s ∈ Ioo (0 : ℝ) 1) : fourth (g s) := by
  -- BEGIN PROOF
  have hd : (s : ℂ) ∈ unitBall := real_disk ⟨hz.1.le, hz.2⟩
  have hn := square_negative hc hz.1 (hs _ (small_square hz)).2 (h.equation _ hd)
  exact (square_sign hn).2 (hs s hz).1
  -- END PROOF

end LeanLibrary.ZeroRayLanding

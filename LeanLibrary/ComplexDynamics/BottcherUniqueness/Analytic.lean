module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Defs

public section

namespace LeanLibrary.BottcherUniqueness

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

theorem series_agree {f g : ℂ → ℂ} {c : ℂ} (hf : ExternalSeries c f) (hg : ExternalSeries c g)
    (he : f =ᶠ[𝓝 0] g) : EqOn f g unitBall := by
  -- BEGIN PROOF
  exact hf.analytic.eqOn_of_preconnected_of_eventuallyEq hg.analytic
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) he
  -- END PROOF

end LeanLibrary.BottcherUniqueness

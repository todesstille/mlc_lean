module

public import LeanLibrary.ComplexDynamics.CanonicalRays.Defs

public section

namespace LeanLibrary.CanonicalRays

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

theorem joint_sequence {p : ℕ → ℂ × ℂ} {x : ℂ × ℂ}
    (hc : ∀ c ∈ mandelbrotSet, ExteriorChart c (seriesAt c))
    (hx : x ∈ mandelbrotSet ×ˢ puncturedBall)
    (hp : ∀ n, p n ∈ mandelbrotSet ×ˢ puncturedBall)
    (hl : Tendsto p atTop (𝓝 x)) :
    Tendsto (externalAt ∘ p) atTop (𝓝 (externalAt x)) := by
  -- BEGIN PROOF
  exact moving_external (F := fun n => seriesAt (p n).1) (hc x.1 hx.1).toExternalSeries
    ((continuous_fst.tendsto x).comp hl)
    (fun n => (hc (p n).1 (hp n).1).toExternalSeries)
    ((continuous_snd.tendsto x).comp hl) hx.2
  -- END PROOF

end LeanLibrary.CanonicalRays

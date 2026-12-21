module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Defs

public section

namespace LeanLibrary.CompactRayArc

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

theorem trace_compact {u : ℂ} {S : Set ℝ} (hu : ‖u‖ = 1) (hs : IsCompact S) (hp : S ⊆ Ioi 0) :
    IsCompact (traceSet u S) := by
  -- BEGIN PROOF
  have hsub : mandelbrotSet ×ˢ S ⊆ mandelbrotSet ×ˢ Ioi 0 :=
    Set.prod_mono_right hp
  exact (isCompact_mandelbrotSet.prod hs).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk ((continuous_rayAt hu).mono hsub))
  -- END PROOF

end LeanLibrary.CompactRayArc

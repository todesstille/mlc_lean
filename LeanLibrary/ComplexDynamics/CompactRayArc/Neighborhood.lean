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

theorem good_near {c : ℂ} {B : Set ℂ} (hb : IsClosed B) (hc : c ∉ B) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ mandelbrotSet ∧ d ∉ B := by
  -- BEGIN PROOF
  have hM : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ mandelbrotSet := self_mem_nhdsWithin
  have hB : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∉ B :=
    mem_nhdsWithin_of_mem_nhds (hb.isOpen_compl.mem_nhds hc)
  exact hM.and hB
  -- END PROOF

end LeanLibrary.CompactRayArc

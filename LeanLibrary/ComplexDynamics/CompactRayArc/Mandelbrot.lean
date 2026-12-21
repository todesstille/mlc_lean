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

theorem cusp_in_mandelbrot : (1/4 : ℂ) ∈ mandelbrotSet := by
  -- BEGIN PROOF
  have hc : ((1 / 4 : ℝ) : ℂ) ∈ mandelbrotSet := Complex.ofReal_mem_mandelbrotSet_iff.mpr
    ⟨by norm_num, le_rfl⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hc
  -- END PROOF

end LeanLibrary.CompactRayArc

module

public import LeanLibrary.ComplexDynamics.FiniteExceptions.Defs

public section

namespace LeanLibrary.FiniteExceptions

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
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents

theorem regular_neighborhood {p : ℕ} {c : ℂ} (hf : (exceptionSet p).Finite)
    (hc : c ∈ rayRegular p) : rayRegular p ∈ 𝓝[mandelbrotSet] c := by
  -- BEGIN PROOF
  have hcompl : (exceptionSet p)ᶜ ∈ 𝓝 c :=
    hf.isClosed.isOpen_compl.mem_nhds hc.2
  have havoid : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ (exceptionSet p)ᶜ :=
    nhdsWithin_le_nhds hcompl
  have hmem : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ mandelbrotSet := self_mem_nhdsWithin
  exact hmem.and havoid
  -- END PROOF

end LeanLibrary.FiniteExceptions

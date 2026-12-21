module

public import LeanLibrary.ComplexDynamics.ConstantPortrait.Defs

public section

namespace LeanLibrary.ConstantPortrait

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

theorem predicate_local {P : ℂ → Prop} {S : Set ℂ} {c : ℂ} (hs : S ⊆ mandelbrotSet)
    (ha : P c → ∀ᶠ d in 𝓝[mandelbrotSet] c, P d)
    (hb : ¬ P c → ∀ᶠ d in 𝓝[mandelbrotSet] c, ¬ P d) :
    ∀ᶠ d in 𝓝[S] c, P c ↔ P d := by
  -- BEGIN PROOF
  by_cases hc : P c
  · filter_upwards [(ha hc).filter_mono (nhdsWithin_mono c hs)] with d hd
    exact ⟨fun _ => hd, fun _ => hc⟩
  · filter_upwards [(hb hc).filter_mono (nhdsWithin_mono c hs)] with d hd
    exact ⟨fun h => (hc h).elim, fun h => (hd h).elim⟩
  -- END PROOF

end LeanLibrary.ConstantPortrait

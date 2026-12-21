module

public import LeanLibrary.ComplexDynamics.RayPersistence.Result
public import LeanLibrary.ComplexDynamics.Satellite.Implicit
public import LeanLibrary.ComplexDynamics.QuadraticContact.Parameter

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticLanding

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

structure FixedMark (p : ℕ) (c x : ℂ) (A : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ A c
  center : A c = x
  fixed : ∀ᶠ d in 𝓝 c, (quadraticMap d)^[p] (A d) = A d
  unique : ∀ᶠ w in 𝓝 ((c,x) : ℂ × ℂ), (quadraticMap w.1)^[p] w.2 = w.2 → A w.1 = w.2

structure RayMark (p : ℕ) (c u x : ℂ) (A : ℂ → ℂ) : Prop extends FixedMark p c x A where
  landing : ∀ᶠ d in 𝓝[mandelbrotSet] c, landsAt d u (A d)

end LeanLibrary.AnalyticLanding

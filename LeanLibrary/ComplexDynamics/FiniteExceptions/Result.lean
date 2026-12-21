module

public import LeanLibrary.ComplexDynamics.FiniteExceptions.Fiber
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Component
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Components
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Single
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Roots
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Divisors
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Locus
public import LeanLibrary.ComplexDynamics.FiniteExceptions.Openness

public section
noncomputable section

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

variable {p : ℕ} {S : Set ℂ} {c d : ℂ}

theorem finite_components (hp : 0 < p) : {V | IsComponent p V}.Finite :=
  components_finite (center_finite hp) (fun _ hv => component_center hv)

theorem finite_roots (hp : 0 < p) : (rootParameters p).Finite :=
  roots_finite (finite_components hp) (fun _ hv => root_subsingleton hv)

theorem finite_exceptions (hp : 0 < p) : (exceptionSet p).Finite :=
  exceptions_finite hp (fun _ hn => finite_roots hn)

theorem finite_portrait_cut (hp : 0 < p) :
    (exceptionSet p).Finite ∧ exceptionSet p ⊆ frontier mandelbrotSet ∧
    ∀ V ⊆ mandelbrotSet \ exceptionSet p, IsPreconnected V →
      ∀ a ∈ V, ∀ b ∈ V, portraitEq p a b := by
  refine ⟨finite_exceptions hp,fun _ he => exceptional_boundary he,?_⟩
  intro V hv hs a ha b hb
  have hr : V ⊆ rayRegular p := by rwa [regular_eq]
  exact portrait_invariant hs hr hp ha hb

end LeanLibrary.FiniteExceptions

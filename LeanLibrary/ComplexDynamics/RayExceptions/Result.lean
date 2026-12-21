module

public import LeanLibrary.ComplexDynamics.RayExceptions.Equivalence
public import LeanLibrary.ComplexDynamics.RayExceptions.Boundary
public import LeanLibrary.ComplexDynamics.RayExceptions.Interior
public import LeanLibrary.ComplexDynamics.RayExceptions.Unit
public import LeanLibrary.ComplexDynamics.RayExceptions.Component
public import LeanLibrary.ComplexDynamics.RayExceptions.Exists
public import LeanLibrary.ComplexDynamics.RayExceptions.Divide

public section
noncomputable section

namespace LeanLibrary.RayExceptions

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

variable {p : ℕ} {c u x : ℂ}

theorem regular_interior (p : ℕ) : interior mandelbrotSet ⊆ rayRegular p :=
  interior_regular (fun _ he => exceptional_boundary he)

theorem regular_repelling (hc : c ∈ rayRegular p) (hp : 0 < p)
    (hu : periodicDirection p u) (hl : landsAt c u x) :
    1 < ‖deriv ((quadraticMap c)^[p]) x‖ := by
  by_contra hn
  exact hc.2 ((exceptional_iff hp).mpr ⟨x,unit_of_neutral hc.1 hp hu hl hn⟩)

theorem regular_analytic (hc : c ∈ rayRegular p) (hp : 0 < p)
    (hu : periodicDirection p u) (hl : landsAt c u x) :
    ∃ A, RayMark p c u x A ∧ ∀ᶠ d in 𝓝 c, 1 < ‖deriv ((quadraticMap d)^[p]) (A d)‖ :=
  landing_branch hc.1 hu.1 hp hu.2 hl (regular_repelling hc hp hu hl)

end LeanLibrary.RayExceptions

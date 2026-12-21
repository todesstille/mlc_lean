module

public import LeanLibrary.ComplexDynamics.RayExceptions.Defs

public section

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

theorem exceptional_iff {p : ℕ} {c : ℂ} (hp : 0 < p) :
    exceptional p c ↔ ∃ z, UnitTime c z p := by
  -- BEGIN PROOF
  rw [formal_period_iff hp]
  constructor
  · rintro ⟨n, S, hdiv, hroot⟩
    exact ⟨n, hroot.2.2, hdiv⟩
  · rintro ⟨n, hpar, hdiv⟩
    obtain ⟨S, hroot, _⟩ := unique_root_component hpar
    exact ⟨n, S, hdiv, hroot⟩
  -- END PROOF

end LeanLibrary.RayExceptions

module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Defs

public section

namespace LeanLibrary.BottcherUniqueness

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

theorem series_approx {g : ℂ → ℂ} {c : ℂ} (h : ExternalSeries c g) : Approx c g := by
  -- BEGIN PROOF
  refine ⟨h.analytic, ?_, h.bound, external_maps h⟩
  simp [realStart, h.normalized]
  -- END PROOF

end LeanLibrary.BottcherUniqueness

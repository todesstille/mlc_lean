module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Defs

public section

namespace LeanLibrary.ExternalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization

theorem external_regular {g : ℂ → ℂ} {c z : ℂ} (h : ExteriorChart c g) (ho : IsOpen puncturedBall)
    (hz : z ∈ puncturedBall) : deriv (externalPoint g) z ≠ 0 := by
  -- BEGIN PROOF
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (analytic_external h.toExternalSeries z hz)).mp ⟨puncturedBall, ho.mem_nhds hz, h.bijective.injOn⟩
  -- END PROOF

end LeanLibrary.ExternalCoordinate

module

public import LeanLibrary.ComplexDynamics.GermTransfer.Maps
public import LeanLibrary.ComplexDynamics.GermTransfer.Punctured
public import LeanLibrary.ComplexDynamics.GermTransfer.Transfer
public import LeanLibrary.ComplexDynamics.GermTransfer.Continuous
public import LeanLibrary.ComplexDynamics.GermTransfer.Dynamics
public import LeanLibrary.ComplexDynamics.GermTransfer.Identity
public import LeanLibrary.ComplexDynamics.GermTransfer.Continuity
public import LeanLibrary.ComplexDynamics.GermTransfer.Separation
public import LeanLibrary.ComplexDynamics.GermTransfer.Global

public section
noncomputable section

namespace LeanLibrary.GermTransfer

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

variable {c : ℂ} {U V : Set ℂ} {H g : ℂ → ℂ}

theorem transport_ratio (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g) (p : GermData c U H)
    (hv : V ⊆ puncturedBall) (hu : MapsTo (externalPoint g) V U) :
    HasRatio (transport g H) V := by
  obtain ⟨A,hA,hA'⟩ := p.direct
  obtain ⟨B,hB⟩ := disk_log_exists h.toExternalSeries p.inside
  obtain ⟨D,hD⟩ := disk_log_exists h.toExternalSeries (critical_filled hc)
  have he := physical_nonzero hc h hv hu
  have hm := physical_maps h p hv hu
  obtain ⟨hj,hj'⟩ := transport_maps h hm
  have ht := transport_continuous h p hv hu hm
  refine ⟨_,ratio_continuous ((analytic_external h.toExternalSeries).continuousOn.mono hv)
    he hv ht hj hA hB.1 hD.1,?_⟩
  intro z hz
  exact ratio_value (A := A) (hv hz) (hj hz) (series_ne_zero hc h.toExternalSeries (hv hz))
    (outside_distinct (hm hz) p.inside) (hj' z hz) (hA' _ (he hz)) hB hD

end LeanLibrary.GermTransfer

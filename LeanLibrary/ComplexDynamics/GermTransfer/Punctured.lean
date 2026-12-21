module

public import LeanLibrary.ComplexDynamics.GermTransfer.Defs

public section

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

theorem physical_nonzero {c : ℂ} {U V : Set ℂ} {g : ℂ → ℂ} (hc : c ∈ mandelbrotSet)
    (h : ExteriorChart c g) (hv : V ⊆ puncturedBall) (hu : MapsTo (externalPoint g) V U) :
    MapsTo (externalPoint g) V (U ∩ puncturedPlane) := by
  -- BEGIN PROOF
  intro z hz
  exact ⟨hu hz, fun he ↦ series_ne_zero hc h.toExternalSeries (hv hz) (mem_singleton_iff.mp he)⟩
  -- END PROOF

end LeanLibrary.GermTransfer

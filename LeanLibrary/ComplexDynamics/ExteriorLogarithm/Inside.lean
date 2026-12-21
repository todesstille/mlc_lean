module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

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

theorem critical_filled {c : ℂ} (hc : c ∈ mandelbrotSet) : (0 : ℂ) ∈ filled c := by
  -- BEGIN PROOF
  exact mem_mandelbrotSet_iff.mp hc
  -- END PROOF

end LeanLibrary.ExteriorLogarithm

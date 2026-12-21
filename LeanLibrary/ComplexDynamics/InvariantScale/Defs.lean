module

public import LeanLibrary.ComplexDynamics.DoublingLog.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.InvariantScale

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

def rightPlane : Set ℂ := {w | 0 < w.re}
def relativeShift (L : ℂ → ℂ) (z : ℂ) := 1 - L z / (depth z : ℂ)
def midBand (T : ℝ) : Set ℂ :=
  {z | Real.exp (-(T/2)) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-(T/4))}

end LeanLibrary.InvariantScale

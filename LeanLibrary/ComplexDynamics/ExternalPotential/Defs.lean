module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalPotential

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

def potential (c : ℂ) : ℂ → ℝ := (quadraticPoly c).dynamicalGreen
def smallTerm (g : ℂ → ℂ) (z : ℂ) (n : ℕ) :=
  ((2 : ℝ)⁻¹)^n * Real.log ‖g (squareIter n z)‖

end LeanLibrary.ExternalPotential

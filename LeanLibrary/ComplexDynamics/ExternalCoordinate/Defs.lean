module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Result

@[expose] public section
noncomputable section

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

def diskCoord (g : ℂ → ℂ) : ℂ → ℂ :=
  invFunOn (externalPoint g) puncturedBall

end LeanLibrary.ExternalCoordinate

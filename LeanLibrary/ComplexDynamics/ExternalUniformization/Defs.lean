module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

structure ExteriorChart (c : ℂ) (g : ℂ → ℂ) : Prop extends ExternalSeries c g where
  bijective : BijOn (externalPoint g) puncturedBall (outside c)

end LeanLibrary.ExternalUniformization

module

public import LeanLibrary.ComplexDynamics.InvariantScale.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorRescaling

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

def rescaledArg (z w : ℂ) := z * Complex.exp ((depth z : ℂ) * (1 - w))
def rescale (g : ℂ → ℂ) (z w : ℂ) := externalPoint g (rescaledArg z w)

structure Approach (a : ℕ → ℂ) : Prop where
  domain : ∀ n, a n ∈ puncturedBall
  limit : Tendsto (fun n => depth (a n)) atTop (𝓝 0)

end LeanLibrary.ExteriorRescaling

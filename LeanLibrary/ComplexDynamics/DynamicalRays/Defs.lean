module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.DynamicalRays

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

def radiusPoint (u : ℂ) (t : ℝ) : ℂ := u * (Real.exp (-t) : ℂ)
def dynRay (g : ℂ → ℂ) (u : ℂ) (t : ℝ) : ℂ := externalPoint g (radiusPoint u t)
def Lands (g : ℂ → ℂ) (u x : ℂ) : Prop :=
  Tendsto (dynRay g u) (𝓝[>] (0 : ℝ)) (𝓝 x)
def direction (θ : ℝ) : ℂ := Complex.exp (-(θ : ℂ) * (2 * Real.pi * Complex.I))

end LeanLibrary.DynamicalRays

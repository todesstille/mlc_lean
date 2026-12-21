module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Result
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCluster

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

structure Cluster (g : ℂ → ℂ) (a : ℕ → ℂ) (s : ℕ → ℕ) (f : ℂ → ℂ) : Prop where
  increasing : StrictMono s
  analytic : AnalyticOnNhd ℂ f rightPlane
  limit : TendstoLocallyUniformlyOn (fun n => rescale g (a (s n))) f atTop rightPlane

end LeanLibrary.ExteriorCluster

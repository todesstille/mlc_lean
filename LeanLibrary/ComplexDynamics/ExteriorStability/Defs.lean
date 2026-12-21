module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStability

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
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

structure SeriesLimit (F : ℕ → ℂ → ℂ) (s : ℕ → ℕ) (f : ℂ → ℂ) : Prop where
  increasing : StrictMono s
  analytic : AnalyticOnNhd ℂ f unitBall
  limit : TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop unitBall

end LeanLibrary.ExteriorStability

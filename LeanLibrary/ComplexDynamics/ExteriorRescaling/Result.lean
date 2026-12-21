module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Radius
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Domain
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Analytic
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Potential
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.One
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Shift
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Uniform
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Estimate
public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Compact

public section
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

variable {g : ℂ → ℂ} {c z w : ℂ} {a : ℕ → ℂ}

theorem arg_properties (hz : z ∈ puncturedBall) (hw : w ∈ rightPlane) :
    rescaledArg z w ∈ puncturedBall ∧ depth (rescaledArg z w) = depth z * w.re :=
  arg_domain hz hw (arg_radius hz w)

theorem rescale_regular (h : ExternalSeries c g) (hz : z ∈ puncturedBall) :
    AnalyticOnNhd ℂ (rescale g z) rightPlane :=
  rescale_analytic h (fun _ hw => (arg_properties hz hw).1)

theorem rescale_family (h : ExternalSeries c g) (ha : Approach a) :
    TauCeti.IsLocallyBoundedOn (fun n => rescale g (a n)) rightPlane := by
  obtain ⟨B,hB,hb⟩ := depth_bounded ha
  apply TauCeti.isLocallyBoundedOn_def.mpr
  intro S hS hs
  obtain ⟨M,hm⟩ := compact_real_bound hs
  refine ⟨4 * Real.exp (B*M),?_⟩
  intro n w hw
  obtain ⟨hd,he⟩ := arg_properties (ha.domain n) (hS hw)
  exact rescale_bound h hd he (hb n) hB (hS hw) (hm w hw)

end LeanLibrary.ExteriorRescaling

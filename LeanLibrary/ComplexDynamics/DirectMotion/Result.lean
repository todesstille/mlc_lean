module

public import LeanLibrary.ComplexDynamics.DirectMotion.Continuous
public import LeanLibrary.ComplexDynamics.DirectMotion.Nonzero
public import LeanLibrary.ComplexDynamics.DirectMotion.Endpoints
public import LeanLibrary.ComplexDynamics.DirectMotion.Lift
public import LeanLibrary.ComplexDynamics.DirectMotion.Restrict
public import LeanLibrary.ComplexDynamics.DirectMotion.Combine
public import LeanLibrary.ComplexDynamics.DirectMotion.Map

public section
noncomputable section

namespace LeanLibrary.DirectMotion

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

variable {H : ℂ → ℂ} {F : unitInterval × ℂ → ℂ}

theorem direct_of_motion (h : Motion H F) : Direct H := by
  obtain ⟨L,hL,he⟩ := lift_path_family (path_continuous h.continuous)
    (path_nonzero h) (fun w => (path_endpoints h w).1)
  obtain ⟨A,hA,hf⟩ := final_slice hL
  exact direct_of_path hA hf he (fun w => (path_endpoints h w).2)

end LeanLibrary.DirectMotion

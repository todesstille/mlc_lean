module

public import LeanLibrary.ComplexDynamics.PositiveOrientation.Circle
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Nonzero
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Continuity
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Secant
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Initial
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Radial
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Lift
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Endpoint
public import LeanLibrary.ComplexDynamics.PositiveOrientation.Restriction

public section
noncomputable section

namespace LeanLibrary.PositiveOrientation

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
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity

variable {H : ℂ → ℂ} {r : ℝ}

theorem direct_of_circle (hc : Continuous H) (hi : Injective H)
    (hr : 0 < r) (hw : windingOne H r) : Direct H := by
  obtain ⟨hs,hz⟩ := secant_properties hc hi
  obtain ⟨hq,hn⟩ := radial_properties (ray_continuous r) (ray_nonzero hr) hs hz
  obtain ⟨B,hB,h0⟩ := radial_log_start hw (ray_continuous r) (base_in_circle hr)
  obtain ⟨L,hL,he⟩ := lift_with_initial hq hn hB h0
  obtain ⟨A,hA,hf⟩ := final_slice hL
  exact direct_of_path hA hf he (ray_end H r)

theorem direct_iff_circle (hc : Continuous H) (hi : Injective H) (hr : 0 < r) :
    Direct H ↔ windingOne H r :=
  ⟨fun h => circle_of_direct h hr,direct_of_circle hc hi hr⟩

end LeanLibrary.PositiveOrientation

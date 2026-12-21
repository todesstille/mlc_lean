module

public import LeanLibrary.ComplexDynamics.OuterCoordinates.Point
public import LeanLibrary.ComplexDynamics.OuterCoordinates.Forward
public import LeanLibrary.ComplexDynamics.OuterCoordinates.Backward
public import LeanLibrary.ComplexDynamics.OuterCoordinates.Analytic
public import LeanLibrary.ComplexDynamics.OuterCoordinates.Coordinate
public import LeanLibrary.ComplexDynamics.OuterCoordinates.Swap

public section
noncomputable section

namespace LeanLibrary.OuterCoordinates

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap

variable {K : Set ℂ} {f : ℂ → ℂ}

theorem point_spec (h : OuterMap K f) {z : ℂ} (hz : z ∈ puncturedBall) :
    outerPoint K f z ∈ Kᶜ ∧ outerCoord f (outerPoint K f z) = z :=
  point_outside h hz (param_nonzero h hz)

theorem outer_coordinates (h : OuterMap K f) :
    BijOn (outerPoint K f) puncturedBall Kᶜ ∧ BijOn (outerCoord f) Kᶜ puncturedBall :=
  inverses_bijective (fun _ hz => point_spec h hz) (fun _ hw => point_inside h hw)

theorem point_analytic (h : OuterMap K f) :
    AnalyticOnNhd ℂ (outerPoint K f) puncturedBall :=
  outer_analytic h (fun _ hz => param_nonzero h hz)

end LeanLibrary.OuterCoordinates

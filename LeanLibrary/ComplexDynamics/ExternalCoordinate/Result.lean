module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Open
public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Inverse
public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Domain
public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Regular
public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Analytic
public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Conjugate
public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Modulus

public section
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

variable {g : ℂ → ℂ} {c w : ℂ}

theorem coord_regular (h : ExteriorChart c g) (hw : w ∈ outside c) :
    AnalyticAt ℂ (diskCoord g) w ∧ deriv (diskCoord g) w ≠ 0 := by
  have hz := coord_maps h hw
  have hr := inverse_regular_at punctured_open hz
    (analytic_external h.toExternalSeries _ hz) (external_regular h punctured_open hz)
    (inverse_on h).1
  rwa [(inverse_on h).2 hw] at hr

theorem coord_analytic (h : ExteriorChart c g) :
    AnalyticOnNhd ℂ (diskCoord g) (outside c) :=
  fun _ hw => (coord_regular h hw).1

theorem coord_equation (h : ExteriorChart c g) (hw : w ∈ outside c) :
    diskCoord g (quadraticMap c w) = diskCoord g w ^ 2 :=
  coord_square h (inverse_on h) (coord_maps h) hw

end LeanLibrary.ExternalCoordinate

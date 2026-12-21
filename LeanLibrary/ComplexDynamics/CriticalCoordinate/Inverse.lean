module

public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Defs

public section

namespace LeanLibrary.CriticalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability

theorem critical_inverse {c : ℂ} (hv : c ∈ aboveCritical c) :
    criticalCoord c ∈ puncturedBall ∧ highPoint c (basinSeries c) (criticalCoord c) = c := by
  -- BEGIN PROOF
  have h := high_bijection c
  exact ⟨h.surjOn.mapsTo_invFunOn hv, h.invOn_invFunOn.2 hv⟩
  -- END PROOF

end LeanLibrary.CriticalCoordinate

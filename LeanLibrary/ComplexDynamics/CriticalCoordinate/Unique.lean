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

theorem critical_unique {c z : ℂ} (hz : z ∈ puncturedBall) (he : highPoint c (basinSeries c) z = c) :
    z = criticalCoord c := by
  -- BEGIN PROOF
  have hi := (high_bijection c).invOn_invFunOn.1 hz
  change invFunOn (highPoint c (basinSeries c)) puncturedBall
    (highPoint c (basinSeries c) z) = z at hi
  rw [he] at hi
  exact hi.symm
  -- END PROOF

end LeanLibrary.CriticalCoordinate

module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Scale
public import LeanLibrary.ComplexDynamics.ScaledIteration.Domain
public import LeanLibrary.ComplexDynamics.ScaledIteration.Bound
public import LeanLibrary.ComplexDynamics.ScaledIteration.Limit
public import LeanLibrary.ComplexDynamics.ScaledIteration.Target
public import LeanLibrary.ComplexDynamics.ScaledIteration.Orbit
public import LeanLibrary.ComplexDynamics.ScaledIteration.Regular
public import LeanLibrary.ComplexDynamics.ScaledIteration.Identify

public section
noncomputable section

namespace LeanLibrary.ScaledIteration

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

theorem basin_series (c : ℂ) : HighSeries c (basinSeries c) := Classical.choose_spec (high_exists c)

theorem high_iter_zero (c : ℂ) {z : ℂ} (hz : z ∈ unitBall) :
    Tendsto (fun n => highIter c n z) atTop (𝓝 0) :=
  step_zero hz (step_bound c hz)

theorem high_iterate {c z : ℂ} {g : ℂ → ℂ} (h : HighSeries c g)
    (hz : z ∈ puncturedBall) (n : ℕ) :
    (quadraticMap c)^[n] (highPoint c g z) = highPoint c g (highIter c n z) :=
  high_orbit h (step_domain c hz) n

end LeanLibrary.ScaledIteration

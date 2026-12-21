module

public import LeanLibrary.ComplexDynamics.ParabolicLanding.Trace
public import LeanLibrary.ComplexDynamics.ParabolicLanding.Exceptional
public import LeanLibrary.ComplexDynamics.ParabolicLanding.Neutral
public import LeanLibrary.ComplexDynamics.ParabolicLanding.Fixed
public import LeanLibrary.ComplexDynamics.ParabolicLanding.All
public import LeanLibrary.ComplexDynamics.ParabolicLanding.Criterion

public section
noncomputable section

namespace LeanLibrary.ParabolicLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.ParabolicTails
open LeanLibrary.BoundaryParametrization LeanLibrary.QuadraticRigidity LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParabolicRoots LeanLibrary.FixedRayCycle LeanLibrary.HyperbolicLanding

variable {m : ℕ} {c a x : ℂ}

theorem parabolic_trace (hc : c ∈ mandelbrotSet) (h : UnitReturn c a m) :
    ContinuousLanding c (seriesAt c) :=
  neutral_trace hc h (tail_trace (chosen_chart hc))

theorem exceptional_trace (hc : c ∈ mandelbrotSet) (hm : 0 < m) (he : exceptional m c) :
    ContinuousLanding c (seriesAt c) := by
  obtain ⟨z,hz⟩ := exceptional_return hm he
  exact parabolic_trace hc hz

theorem exceptional_access (hc : c ∈ mandelbrotSet) (hm : 0 < m) (he : exceptional m c)
    (hx : quadraticMap c x = x) (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    ∃ u : ℂ, ∃ n : ℕ, 0 < n ∧ exactDirection n u ∧ landsAt c u x ∧
      allAccess (seriesAt c) x = angularOrbit n u :=
  fixed_periodic_access hc (exceptional_trace hc hm he) hx hr

end LeanLibrary.ParabolicLanding

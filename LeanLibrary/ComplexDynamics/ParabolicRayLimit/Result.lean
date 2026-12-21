module

public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Height
public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Last
public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Multiplier
public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Exclude
public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Avoid
public import LeanLibrary.ComplexDynamics.ParabolicRayLimit.Trap

public section
noncomputable section

namespace LeanLibrary.ParabolicRayLimit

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
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization
open LeanLibrary.ParameterLevels
open LeanLibrary.DecreasingContinua
open LeanLibrary.MandelbrotConnected
open LeanLibrary.DynamicalRays LeanLibrary.FiniteClusterLimit LeanLibrary.BottcherUniqueness LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions LeanLibrary.ParabolicRoots LeanLibrary.PeriodicLanding
open LeanLibrary.ParameterRays
open LeanLibrary.UpperRayContinuity
open LeanLibrary.UpperRayBarrier

variable {p : ℕ} {u c x : ℂ}

theorem parabolic_dynamic_end (hp : 0 < p) (hu : periodicDirection p u)
    (hc : c ∈ endPoints (parameterRay u)) (hl : landsAt c u x) : UnitTime c x p := by
  have hm := parameter_cluster_height hu.1 hc
  apply unit_of_neutral hm hp hu hl
  intro hr
  have hf := periodic_end hm hu.1 hu.2 hl
  have hx := repelling_ne_value hp hf hr (fun _ h => last_derivative (last_critical h))
  obtain ⟨r,h0,h1,hb⟩ := persistent_barrier hf hr (dist_pos.mpr hx)
  obtain ⟨s,hs,hi⟩ := start_arc (stretch_scale hp) h0 hl
  apply cluster_avoids_trap hc hs h1
  filter_upwards [hb,upper_arc_near hm hu.1 hs hi] with d hf' hi'
  exact critical_trap hp hu hf' hi'

theorem parabolic_cluster (hp : 0 < p) (hu : periodicDirection p u)
    (hc : c ∈ endPoints (parameterRay u)) : c ∈ exceptionSet p := by
  obtain ⟨x,hl,_⟩ := end_exists (parameter_cluster_height hu.1 hc) hp hu
  exact (exceptional_iff hp).mpr ⟨x,parabolic_dynamic_end hp hu hc hl⟩

end LeanLibrary.ParabolicRayLimit

module

public import LeanLibrary.ComplexDynamics.PeriodicParameterLanding.Cluster
public import LeanLibrary.ComplexDynamics.PeriodicParameterLanding.Convergence
public import LeanLibrary.ComplexDynamics.PeriodicParameterLanding.Unique
public import LeanLibrary.ComplexDynamics.PeriodicParameterLanding.ClusterPoint
public import LeanLibrary.ComplexDynamics.PeriodicParameterLanding.Return

public section
noncomputable section

namespace LeanLibrary.PeriodicParameterLanding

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
open LeanLibrary.ParabolicRayLimit
open LeanLibrary.RationalLanding LeanLibrary.PeriodicDirections

variable {p : ℕ} {c u : ℂ}

theorem periodic_parameter_landing (hp : 0 < p) (hu : periodicDirection p u) :
    ∃! c, ParameterLands u c := by
  obtain ⟨c,_,hc⟩ := parameter_converges hu.1 (parameter_finite hp hu)
  exact ⟨c,hc,fun _ hd => parameter_landing_unique hd hc⟩

theorem landing_parabolic (hp : 0 < p) (hu : periodicDirection p u) (hc : ParameterLands u c) :
    c ∈ frontier mandelbrotSet ∧
    (∃ x, landsAt c u x ∧ UnitTime c x p) ∧
    (∃ n : ℕ, n ∣ p ∧ ∃! S : Set ℂ, IsRoot n S c) := by
  have he := lands_cluster hc
  obtain ⟨x,hl,_⟩ := end_exists (parameter_cluster_height hu.1 he) hp hu
  have ht := parabolic_dynamic_end hp hu he hl
  exact ⟨exceptional_boundary (parabolic_cluster hp hu he),⟨x,hl,ht⟩,root_for_neutral ht⟩

end LeanLibrary.PeriodicParameterLanding

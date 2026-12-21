module

public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Input
public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Basin
public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Compose
public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Time
public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Tube
public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Start

public section
noncomputable section

namespace LeanLibrary.UpperRayContinuity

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

variable {u c x : ℂ} {D s r a : ℝ}

theorem joint_upper (hu : ‖u‖ = 1) (p : ℂ × ℝ) (hp : potential p.1 0 < p.2) :
    ContinuousAt (fun q : ℂ × ℝ => upperRay q.1 u q.2) p :=
  upper_joint (input_continuous u) (fun _ hz => basin_joint hz) hu hp

theorem upper_tail_continuous (hu : ‖u‖ = 1) (ha : potential c 0 < a) :
    ContinuousOn (upperRay c u) (Ici a) :=
  upper_time ha (joint_upper hu)

theorem upper_arc_near (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hs : 0 < s)
    (hi : arcInside (dynRay (seriesAt c) u) x r s D) :
    ∀ᶠ d in 𝓝 c, arcInside (upperRay d u) x r s D := by
  apply time_tube (K := Icc s (D*s)) (f := fun q => upperRay q.1 u q.2)
    isCompact_Icc isOpen_ball
  · intro t ht
    apply joint_upper hu
    change potential c 0 < t
    rw [connected_zero hc]
    exact hs.trans_le ht.1
  · intro t ht
    change upperRay c u t ∈ ball x r
    rw [upper_connected hc hu (hs.trans_le ht.1)]
    exact hi t ht

end LeanLibrary.UpperRayContinuity

module

public import LeanLibrary.ComplexDynamics.RightRoot.Square
public import LeanLibrary.ComplexDynamics.RightRoot.Real
public import LeanLibrary.ComplexDynamics.RightRoot.Slit
public import LeanLibrary.ComplexDynamics.RightRoot.Regular
public import LeanLibrary.ComplexDynamics.RightRoot.Estimate
public import LeanLibrary.ComplexDynamics.RightRoot.Distance
public import LeanLibrary.ComplexDynamics.RightRoot.Next
public import LeanLibrary.ComplexDynamics.RightRoot.Difference

public section
noncomputable section

namespace LeanLibrary.RightRoot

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
open LeanLibrary.PeriodicParameterLanding

theorem small_root {z : ℂ} (hz : ‖z-1‖ ≤ 1/3) :
    rightRoot z ^ 2 = z ∧ 3/4 ≤ (rightRoot z).re ∧ ‖rightRoot z - 1‖ ≤ 1/4 := by
  have he := right_square (slitPlane_ne_zero (root_slit hz))
  have hs : ‖rightRoot z ^ 2 - 1‖ ≤ 1/3 := by rwa [he]
  have hl := root_real_lower (right_nonnegative z) hs
  exact ⟨he,hl,root_distance hl hs⟩

end LeanLibrary.RightRoot

module

public import LeanLibrary.ComplexDynamics.FarParameter.Open
public import LeanLibrary.ComplexDynamics.FarParameter.Large
public import LeanLibrary.ComplexDynamics.FarParameter.Outside
public import LeanLibrary.ComplexDynamics.FarParameter.Lower
public import LeanLibrary.ComplexDynamics.FarParameter.Height
public import LeanLibrary.ComplexDynamics.FarParameter.Small
public import LeanLibrary.ComplexDynamics.FarParameter.Control
public import LeanLibrary.ComplexDynamics.FarParameter.Local

public section
noncomputable section

namespace LeanLibrary.FarParameter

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
open LeanLibrary.RightRoot
open LeanLibrary.DeepApproximation
open LeanLibrary.HighRayAnalyticity
open LeanLibrary.HighRayLevels
open LeanLibrary.RaySheet
open LeanLibrary.SheetRoot
open LeanLibrary.OrientedSheet
open LeanLibrary.SheetDescent
open LeanLibrary.RayFamilyDescent
open LeanLibrary.RayAgreement
open LeanLibrary.CompleteRays

variable {c z : ℂ}

theorem far_lower (hc : c ∈ farSet) : 1/2 ≤ ‖scaledParameter c‖ :=
  scaled_lower (far_escaping hc).1 (far_escaping hc).2.2 hc

theorem below_bound (hz : potential c z ≤ potential c 0) : basinRadius c * ‖z‖ ≤ 2 := by
  by_cases h : 2 ≤ ‖z‖ ∧ 2*‖c‖ ≤ ‖z‖^2
  · exact far_height_bound hz h.1 h.2
  · exact far_small_bound h

theorem below_size (hz : potential c z ≤ potential c 0) : ‖z‖ ≤ 2 / basinRadius c :=
  level_upper (basin_range c).1 (below_bound hz)

end LeanLibrary.FarParameter

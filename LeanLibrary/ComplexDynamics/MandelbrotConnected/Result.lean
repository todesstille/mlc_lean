module

public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Growth
public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Bound
public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Compact
public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Thin
public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Nested
public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Limit

public section
noncomputable section

namespace LeanLibrary.MandelbrotConnected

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

theorem compact_body {t : ℝ} (ht : 0 ≤ t) : IsCompact (greenBody t) :=
  body_compact (body_bound ht (fun _ hc => parameter_lower hc))

theorem mandelbrot_connected : IsConnected mandelbrotSet := by
  obtain ⟨hp,ha,hl⟩ := thin_data
  rw [← bodies_intersection hp hl]
  exact decreasing_continua (bodies_nested ha) (fun n => compact_body (hp n).le)
    (fun n => connected_body (hp n))

end LeanLibrary.MandelbrotConnected

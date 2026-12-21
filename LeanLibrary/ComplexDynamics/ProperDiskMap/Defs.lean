module

public import LeanLibrary.ComplexDynamics.ExteriorProperness.Result
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
noncomputable section

namespace LeanLibrary.ProperDiskMap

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

def lowSet (U : Set ℂ) (f : ℂ → ℂ) (r : ℝ) := {z ∈ U | ‖f z‖ ≤ r}

structure ProperToDisk (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  domain : IsOpen U
  analytic : AnalyticOnNhd ℂ f U
  maps : MapsTo f U unitBall
  compact : ∀ r : ℝ, r < 1 → IsCompact (lowSet U f r)

end LeanLibrary.ProperDiskMap

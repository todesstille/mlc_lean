module

public import LeanLibrary.ComplexDynamics.ProperDiskMap.Defs

public section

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

theorem inverted_low {r : ℝ} (hr : r < 1) :
    lowSet exteriorDomain exteriorCoord r = innerCompact r := by
  -- BEGIN PROOF
  ext w
  constructor
  · rintro ⟨hw, hnorm⟩
    change extendedRadius w ≤ r
    rwa [exterior_modulus hw] at hnorm
  · intro hw
    have hdom := compact_in_domain hr hw
    refine ⟨hdom, ?_⟩
    change ‖exteriorCoord w‖ ≤ r
    rw [exterior_modulus hdom]
    exact hw
  -- END PROOF

end LeanLibrary.ProperDiskMap

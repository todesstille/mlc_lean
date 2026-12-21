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

theorem open_images {U V : Set ℂ} {f : ℂ → ℂ} (h : ProperToDisk U f)
    (hn : ∀ z ∈ U, ¬ (∀ᶠ w in 𝓝 z, f w = f z))
    (hv : V ⊆ U) (ho : IsOpen V) : IsOpen (f '' V) := by
  -- BEGIN PROOF
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have ha := (h.analytic z (hv hz)).eventually_constant_or_nhds_le_map_nhds
  exact (ha.resolve_left (hn z (hv hz))) (Filter.image_mem_map (ho.mem_nhds hz))
  -- END PROOF

end LeanLibrary.ProperDiskMap

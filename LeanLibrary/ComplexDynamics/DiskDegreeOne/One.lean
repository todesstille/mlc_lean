module

public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Defs

public section

namespace LeanLibrary.DiskDegreeOne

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

theorem single_near {U : Set ℂ} {f : ℂ → ℂ} {y : ℂ} (h : ProperToDisk U f)
    (hy : y ∈ regularDisk U f) (hu : uniqueFiber U f y) :
    ∀ᶠ w in 𝓝 y, uniqueFiber U f w := by
  -- BEGIN PROOF
  obtain ⟨x, ⟨hx, hxy⟩, huniq⟩ := hu
  obtain ⟨V, ho, hxV, hVU, hi⟩ := regular_sheet h hx (hxy.symm ▸ hy)
  have hn := nearby_fibers h hy.1 ho (fun z hz he => (huniq z ⟨hz, he⟩).symm ▸ hxV)
  have hm : ∀ᶠ w in 𝓝 y, w ∈ f '' V :=
    (open_on_domain h hVU ho).eventually_mem ⟨x, hxV, hxy⟩
  filter_upwards [hn, hm] with w hw ⟨a, ha, hea⟩
  refine ⟨a, ⟨hVU ha, hea⟩, ?_⟩
  rintro b ⟨hb, heb⟩
  exact hi (hw b hb heb) ha (heb.trans hea.symm)
  -- END PROOF

end LeanLibrary.DiskDegreeOne

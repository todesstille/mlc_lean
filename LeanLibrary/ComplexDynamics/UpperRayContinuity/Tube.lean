module

public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Defs

public section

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

theorem time_tube {K : Set ℝ} {V : Set ℂ} {c : ℂ} {f : ℂ × ℝ → ℂ}
    (hk : IsCompact K) (ho : IsOpen V)
    (hf : ∀ t ∈ K, ContinuousAt f (c,t)) (hs : ∀ t ∈ K, f (c,t) ∈ V) :
    ∀ᶠ d in 𝓝 c, ∀ t ∈ K, f (d,t) ∈ V := by
  -- BEGIN PROOF
  have hW : f ⁻¹' V ∈ (𝓝 c) ×ˢ (𝓝ˢ K) := hk.mem_prod_nhdsSet_of_forall (fun t ht => by
    rw [← nhds_prod_eq]
    exact (hf t ht).tendsto (ho.mem_nhds (hs t ht)))
  obtain ⟨U, hU, W, hWnear, hsub⟩ := Filter.mem_prod_iff.mp hW
  have hnear : ∀ᶠ d in 𝓝 c, d ∈ U := hU
  exact hnear.mono (fun d hd t ht => hsub ⟨hd, subset_of_mem_nhdsSet hWnear ht⟩)
  -- END PROOF

end LeanLibrary.UpperRayContinuity

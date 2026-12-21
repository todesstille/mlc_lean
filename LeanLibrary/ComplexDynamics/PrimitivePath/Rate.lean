module

public import LeanLibrary.ComplexDynamics.PrimitivePath.Defs

public section

namespace LeanLibrary.PrimitivePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch

theorem negative_enters {f : ℂ → ℂ} (hf : f 0 = 1) (hd : HasDerivAt f (-1) 0) :
    Tendsto f (𝓝 0) (𝓝 1) ∧ ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f (t:ℂ) ∈ disk := by
  -- BEGIN PROOF
  refine ⟨?_, enters_disk (s := 1) zero_lt_one hf ?_⟩
  · simpa only [hf] using hd.continuousAt.tendsto
  · simpa only [Complex.ofReal_one] using hd
  -- END PROOF

end LeanLibrary.PrimitivePath

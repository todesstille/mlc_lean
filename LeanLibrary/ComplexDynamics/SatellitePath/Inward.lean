module

public import LeanLibrary.ComplexDynamics.SatellitePath.Defs

public section

namespace LeanLibrary.SatellitePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath

theorem child_inward {q : ℕ} {f : ℂ → ℂ} (hq : 1 < q) (hf : f 0 = 1)
    (hd : HasDerivAt f (-(q:ℂ)^2) 0) :
    Tendsto f (𝓝 0) (𝓝 1) ∧ ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f (t:ℂ) ∈ disk := by
  -- BEGIN PROOF
  refine ⟨?_, enters_disk (s := (q : ℝ) ^ 2) (by positivity) hf ?_⟩
  · simpa only [hf] using hd.continuousAt.tendsto
  · simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using hd
  -- END PROOF

end LeanLibrary.SatellitePath

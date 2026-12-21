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

theorem mirror_locus {p : ℕ} {c x : ℂ} {g f : ℂ → ℂ} (hp : 0 < p) (h : Branch p c x 1 (fun z => c + g z))
    (hf : Tendsto f (𝓝 0) (𝓝 1)) (hi : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f (t:ℂ) ∈ disk)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), g (f t) = g (radiusPath 1 t)) :
    EntersLocus p (radialParameter c 1 g) := by
  -- BEGIN PROOF
  apply enter_via_inverse hp h hf hi
  filter_upwards [he] with t ht
  exact congrArg (fun z : ℂ => c + z) ht
  -- END PROOF

end LeanLibrary.PrimitivePath

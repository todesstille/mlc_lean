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

theorem mirror_coordinate {k j : ℂ → ℂ} (h : Coordinate k 1 j) (hk : k 1 = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), k (mirror k j t) = -k (radiusPath 1 t) := by
  -- BEGIN PROOF
  obtain ⟨hr, he, _⟩ := radius_germ 1
  have ht := (h.analytic.continuousAt.comp_of_eq hr.continuousAt he).tendsto.neg
  change Tendsto (fun t => -k (radiusPath 1 t)) (𝓝 0) (𝓝 (-(k (radiusPath 1 0)))) at ht
  rw [he, hk, neg_zero] at ht
  exact ht.eventually (hk ▸ h.right)
  -- END PROOF

end LeanLibrary.PrimitivePath

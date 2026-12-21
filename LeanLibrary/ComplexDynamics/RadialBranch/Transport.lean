module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem radius_realizes {p : ℕ} {c x l : ℂ} {g b : ℂ → ℂ} (h : Parametrizes c x p l g b)
    (hr : AnalyticAt ℂ (radiusPath l) 0) (he : radiusPath l 0 = l) :
    ∀ᶠ t in 𝓝 (0:ℂ),
      minimalPeriod (quadraticMap (radialParameter c l g t)) (radialMark l b t) = p ∧
      value p (radialParameter c l g t,radialMark l b t) = radiusPath l t := by
  -- BEGIN PROOF
  have ht := hr.continuousAt.tendsto
  rw [he] at ht
  exact ht.eventually h.realizes
  -- END PROOF

end LeanLibrary.RadialBranch

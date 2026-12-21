module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem radial_data {p : ℕ} {c x l : ℂ} {g b : ℂ → ℂ} (h : Parametrizes c x p l g b)
    (hr : AnalyticAt ℂ (radiusPath l) 0) (he : radiusPath l 0 = l) :
    AnalyticAt ℂ (radialParameter c l g) 0 ∧ AnalyticAt ℂ (radialMark l b) 0 ∧
      radialParameter c l g 0 = c ∧ radialMark l b 0 = x := by
  -- BEGIN PROOF
  have hg : AnalyticAt ℂ g (radiusPath l 0) := he.symm ▸ h.param
  have hb : AnalyticAt ℂ b (radiusPath l 0) := he.symm ▸ h.point
  refine ⟨analyticAt_const.add (hg.comp hr), hb.comp hr, ?_, ?_⟩
  · rw [radialParameter, he, h.base, add_zero]
  · rw [radialMark, he, h.value]
  -- END PROOF

end LeanLibrary.RadialBranch

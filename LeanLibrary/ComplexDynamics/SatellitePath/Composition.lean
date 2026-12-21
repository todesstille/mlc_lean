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

theorem child_composition {q : ℕ} {l : ℂ} {F G J : ℂ → ℂ}
    (hf : AnalyticAt ℂ F l) (hk : Coordinate G 1 J) (hb : F l = G 1)
    (hd : deriv J (G 1) * (deriv F l * l) = -(q:ℂ)^2) :
    let ψ := fun t => J (F (radiusPath l t))
    ψ 0 = 1 ∧ HasDerivAt ψ (-(q:ℂ)^2) 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), G (ψ t) = F (radiusPath l t) := by
  -- BEGIN PROOF
  have h0 := (radius_germ l).2.1
  have hF : HasDerivAt (fun t => F (radiusPath l t)) (deriv F l * l) 0 :=
    hf.differentiableAt.hasDerivAt.comp_of_eq 0 (radius_germ l).2.2 h0.symm
  have hbase : F (radiusPath l 0) = G 1 := by rw [h0, hb]
  refine ⟨?_, ?_, ?_⟩
  · change J (F (radiusPath l 0)) = 1
    rw [hbase]
    exact hk.left.self_of_nhds
  · rw [← hd]
    exact hk.inverse.differentiableAt.hasDerivAt.comp_of_eq 0 hF hbase.symm
  · have ht := hF.continuousAt.tendsto
    rw [hbase] at ht
    exact ht.eventually hk.right
  -- END PROOF

end LeanLibrary.SatellitePath

module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem parameter_order {c a : ℂ} {p : ℕ} {f : ℂ → ℂ} {U : ℂ × ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hf0 : f a = 0)
    (he : ∀ᶠ z in 𝓝 a, family c p (f z) z = z)
    (hu : AnalyticAt ℂ U (0,a)) (hn : U (0,a) ≠ 0)
    (hs : ∀ t z, family c p t z - family c p 0 z = t * U (t,z))
    (ho : analyticOrderAt (fun z => z - family c p 0 z) a = 2) :
    analyticOrderAt f a = 2 := by
  -- BEGIN PROOF
  let V (z : ℂ) := U (f z, z)
  have hV : AnalyticAt ℂ V a :=
    hu.comp_of_eq (hf.prod analyticAt_id) (by simp [hf0])
  have hV0 : analyticOrderAt V a = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by simpa only [V, hf0] using hn))
  have heq : (fun z => z - family c p 0 z) =ᶠ[𝓝 a] f * V := by
    filter_upwards [he] with z hz
    simpa only [Pi.mul_apply, V, hz] using hs (f z) z
  rwa [analyticOrderAt_congr heq, analyticOrderAt_mul hf hV, hV0, add_zero] at ho
  -- END PROOF

end LeanLibrary.PrimitiveParameter

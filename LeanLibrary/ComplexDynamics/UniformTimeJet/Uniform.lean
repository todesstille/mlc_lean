module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Defs

public section

namespace LeanLibrary.UniformTimeJet

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants

theorem time_remainder {f : ℂ × ℂ → ℂ} {A : ℂ} {ε : ℝ} (ha : AnalyticAt ℂ f 0)
    (hd : ∀ t : ℂ, fderiv ℂ f 0 (t,0) = A*t) (he : 0 < ε) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 0, ‖f z - f (0,z.2) - A*z.1‖ ≤ ε*‖z.1‖ := by
  -- BEGIN PROOF
  have hc : Continuous (fun z : ℂ × ℂ => (z, ((0 : ℂ), z.2))) :=
    continuous_id.prodMk (continuous_const.prodMk continuous_snd)
  have ht : Tendsto (fun z : ℂ × ℂ => (z, ((0 : ℂ), z.2))) (𝓝 0)
      (𝓝 ((0 : ℂ × ℂ), (0 : ℂ × ℂ))) := hc.tendsto 0
  filter_upwards [ht.eventually (ha.hasStrictFDerivAt.isLittleO.bound he)] with z hz
  change ‖f z - f (0, z.2) - fderiv ℂ f 0 (z - (0, z.2))‖ ≤ ε * ‖z - (0, z.2)‖ at hz
  have hsub : z - (0, z.2) = (z.1, 0) := by
    ext <;> simp
  rw [hsub, hd, Prod.norm_def] at hz
  simpa only [norm_zero, max_eq_left (norm_nonneg _)] using hz
  -- END PROOF

end LeanLibrary.UniformTimeJet

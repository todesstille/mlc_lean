module

public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Defs

public section

namespace LeanLibrary.ParabolicSpaceJet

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
open LeanLibrary.UniformTimeJet

theorem space_remainder {A : ℂ} {q : ℕ} {f L : ℂ → ℂ}
    (ht : Tendsto L (𝓝 0) (𝓝 (q:ℂ)))
    (hf : ∀ᶠ v in 𝓝 (0:ℂ), f v = petalMonomial q A v * L v)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:ℂ), ‖f v - q * petalMonomial q A v‖ ≤ ε*‖petalMonomial q A v‖ := by
  -- BEGIN PROOF
  filter_upwards [hf, ht.eventually (Metric.ball_mem_nhds (q : ℂ) he)] with v hv hclose
  rw [dist_eq_norm] at hclose
  rw [hv, mul_comm (petalMonomial q A v) (L v), ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _)
  -- END PROOF

end LeanLibrary.ParabolicSpaceJet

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

theorem jump_coefficient {q : ℕ} {B L : ℂ → ℂ} (hq : 0 < q)
    (hc : ContinuousAt B 0) (hb : B 0 ≠ 0) (hl : ContinuousAt L 1) (he : L 1 = (q:ℂ)) :
    Tendsto (fun v => B v / B 0 * L (1 + v^q * B v)) (𝓝 0) (𝓝 (q:ℂ)) := by
  -- BEGIN PROOF
  have harg : Tendsto (fun v : ℂ => 1 + v ^ q * B v) (𝓝 0) (𝓝 1) := by
    have hv : Tendsto (fun v : ℂ => v) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [zero_pow hq.ne', zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).add ((hv.pow q).mul hc.tendsto)
  have hL : Tendsto (fun v => L (1 + v ^ q * B v)) (𝓝 0) (𝓝 (q : ℂ)) := by
    rw [← he]
    exact hl.tendsto.comp harg
  have hB : Tendsto (fun v => B v / B 0) (𝓝 0) (𝓝 1) := by
    rw [← div_self hb]
    exact hc.tendsto.div tendsto_const_nhds hb
  rw [← one_mul (q : ℂ)]
  exact hB.mul hL
  -- END PROOF

end LeanLibrary.ParabolicSpaceJet

module

public import LeanLibrary.ComplexDynamics.RepellingPath.Defs

public section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

theorem real_parameter_limit {c : ℂ} {P : ℂ → ℂ} (ha : AnalyticAt ℂ P 0) (he : P 0 = c) :
    Tendsto (fun t : ℝ => P (t:ℂ)) (𝓝[>] 0) (𝓝 c) := by
  -- BEGIN PROOF
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← he]
  exact ha.continuousAt.tendsto.comp ht
  -- END PROOF

end LeanLibrary.RepellingPath

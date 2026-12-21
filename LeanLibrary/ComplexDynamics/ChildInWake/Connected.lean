module

public import LeanLibrary.ComplexDynamics.ChildInWake.Defs

public section

namespace LeanLibrary.ChildInWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters
open LeanLibrary.SatelliteWakeMark
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicWake LeanLibrary.RadialBranch

theorem small_path_image {n : ℕ} {W : Set ℂ} {P : ℂ → ℂ} {r : ℂ}
    (ha : AnalyticAt ℂ P 0) (he : P 0 = r) (hi : EntersLocus n P)
    (hw : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ W) :
    ∃ S : Set ℂ, IsConnected S ∧ S ⊆ locus n ∩ W ∧ r ∈ closure S := by
  -- BEGIN PROOF
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AnalyticAt ℂ P (t : ℂ) :=
    ht.eventually ha.eventually_analyticAt
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.and (hi.and hw))
  have hcont : ContinuousOn (fun t : ℝ => P (t : ℂ)) (Ioo 0 δ) := by
    intro t ht'
    exact ((h ht').1.continuousAt.comp (f := fun t : ℝ => (t : ℂ))
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine ⟨(fun t : ℝ => P (t : ℂ)) '' Ioo 0 δ,
    (isConnected_Ioo hδ).image _ hcont, ?_, ?_⟩
  · rintro _ ⟨t, ht', rfl⟩
    exact (h ht').2
  · apply mem_closure_of_tendsto (real_parameter_limit ha he)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht'
    exact ⟨t, ht', rfl⟩
  -- END PROOF

end LeanLibrary.ChildInWake

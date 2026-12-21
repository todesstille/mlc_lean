module

public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Defs

public section

namespace LeanLibrary.RayRatioAgreement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument

theorem separated_tail {u r : ℂ} {R : ℝ} (hu : ‖u‖ = 1) (hl : ParameterLands u r)
    (hr : 0 < R) : ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧
      closedTrace u r ∩ (ball r R)ᶜ ⊆ parameterRay u '' Ici T ∧
      MapsTo (parameterRay u) (Ici T) (ball r δ)ᶜ := by
  -- BEGIN PROOF
  obtain ⟨T, hT, hs⟩ :=
    end_curve_short hr (end_curve_continuous hu hl) (show endCurve u r 0 = r by simp [endCurve])
  have hzero := (height_membership r).mpr (tip_member hu hl)
  have hopen : IsOpen {z : ℂ | parameterHeight z < T} :=
    isOpen_lt continuous_parameter_height continuous_const
  have hr' : r ∈ {z : ℂ | parameterHeight z < T} := by
    change parameterHeight r < T
    rwa [hzero]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hr')
  refine ⟨T, δ, hT, hδ, ?_, ?_⟩
  · rintro z ⟨hz, hzout⟩
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨t, ht, rfl⟩
    · exact (hzout (mem_ball_self hr)).elim
    · have ht' : 0 < t := ht
      refine ⟨t, ?_, rfl⟩
      change T ≤ t
      by_contra! hlt
      apply hzout
      have hh := hs (show t ∈ Icc 0 T from ⟨ht'.le, hlt.le⟩)
      simpa only [endCurve, ite_eq_right ht'.ne'] using hh
  · intro t ht hb
    have hh : parameterHeight (parameterRay u t) < T := hball hb
    have ht' : T ≤ t := ht
    rw [parameter_ray_height hu (hT.trans_le ht')] at hh
    exact (not_lt_of_ge ht') hh
  -- END PROOF

end LeanLibrary.RayRatioAgreement

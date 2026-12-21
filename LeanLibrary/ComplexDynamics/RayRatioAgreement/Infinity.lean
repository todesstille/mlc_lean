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

theorem parameter_ray_infinity {u : ℂ} (hu : ‖u‖ = 1) :
    Tendsto (parameterRay u) atTop (Bornology.cobounded ℂ) := by
  -- BEGIN PROOF
  apply tendsto_def.mpr
  intro S hS
  have hb : Bornology.IsBounded Sᶜ := Bornology.isBounded_compl_iff.mpr hS
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : ℂ)
  have hc : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := bddAbove_def.mp (hc.bddAbove_image continuous_parameter_height.continuousOn)
  filter_upwards [eventually_gt_atTop (max 0 M)] with t ht
  have ht0 : 0 < t := (le_max_left 0 M).trans_lt ht
  have htM : M < t := (le_max_right 0 M).trans_lt ht
  by_contra htS
  have hh := hM _ (mem_image_of_mem parameterHeight (hr htS))
  rw [parameter_ray_height hu ht0] at hh
  exact htM.not_ge hh
  -- END PROOF

end LeanLibrary.RayRatioAgreement

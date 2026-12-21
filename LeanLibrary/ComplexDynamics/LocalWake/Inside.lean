module

public import LeanLibrary.ComplexDynamics.LocalWake.Defs

public section

namespace LeanLibrary.LocalWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument
open LeanLibrary.RayRatioAgreement
open LeanLibrary.WakeBoundary LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.CommonParameterTip
open LeanLibrary.DynamicalRays

theorem inside_cut_disk {W : Set ℂ} {r a : ℂ} {δ : ℝ} (ha : a ∈ cutDisk Wᶜ r δ) :
    a ∈ W ∧ a ∈ ball r δ := by
  -- BEGIN PROOF
  have hb : a ∈ ball r δ ∧ a ∉ Wᶜ := ha
  exact ⟨Classical.byContradiction hb.2, hb.1⟩
  -- END PROOF

end LeanLibrary.LocalWake

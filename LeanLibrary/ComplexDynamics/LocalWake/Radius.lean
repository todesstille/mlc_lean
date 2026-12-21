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

theorem common_radius {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ δ / 4 ≤ R / 4 ∧ δ / 4 ≤ ε := by
  -- BEGIN PROOF
  refine ⟨min (R / 2) ε, lt_min (half_pos hr) he, ?_, ?_, ?_⟩
  · linarith [min_le_left (R / 2) ε]
  · linarith [min_le_left (R / 2) ε]
  · linarith [min_le_right (R / 2) ε]
  -- END PROOF

end LeanLibrary.LocalWake

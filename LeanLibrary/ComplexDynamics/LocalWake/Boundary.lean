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

theorem boundary_agreement {a b : ℝ} {m : ℕ} {r : ℂ} (h : WakeData a b m r) :
    frontier (openWake a b r) = wakeBoundary a b r := by
  -- BEGIN PROOF
  obtain ⟨c, x, g, hg, hc⟩ := h.witness
  rw [wake_identification hg hc h.left h.right]
  exact exact_wake_boundary hg hc h.left h.right
  -- END PROOF

end LeanLibrary.LocalWake

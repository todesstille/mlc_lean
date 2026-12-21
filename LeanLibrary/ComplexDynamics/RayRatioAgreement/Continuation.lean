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

theorem equal_on_tail {f g : ℝ → ℂ} {T : ℝ} (hf : ContinuousOn f (Ici T)) (hg : ContinuousOn g (Ici T))
    (he : ∀ t ∈ Ici T, Complex.exp (f t) = Complex.exp (g t))
    (hn : ∃ t ∈ Ici T, f t = g t) : EqOn f g (Ici T) := by
  -- BEGIN PROOF
  obtain ⟨t, ht, heq⟩ := hn
  exact arc_log_unique isPreconnected_Ici ht hf hg he heq
  -- END PROOF

end LeanLibrary.RayRatioAgreement

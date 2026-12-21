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

theorem agree_union {K J : Set ℂ} {r : ℂ} {R δ ε : ℝ} (h : AgreesAway K r R δ) (k : AgreesAway J r R ε) :
    AgreesAway (K ∪ J) r R (min δ ε) := by
  -- BEGIN PROOF
  intro a ha b hb L hL he ht z hz
  obtain ⟨hzK | hzJ, hzR⟩ := hz
  · have hs : ball r (min δ ε) ⊆ ball r δ := ball_subset_ball (min_le_left δ ε)
    exact h a (hs ha) b (hs hb) L (hL.mono subset_union_left)
      (fun w hw => he w (Or.inl hw)) ht ⟨hzK, hzR⟩
  · have hs : ball r (min δ ε) ⊆ ball r ε := ball_subset_ball (min_le_right δ ε)
    exact k a (hs ha) b (hs hb) L (hL.mono subset_union_right)
      (fun w hw => he w (Or.inr hw)) ht ⟨hzJ, hzR⟩
  -- END PROOF

end LeanLibrary.LocalWake

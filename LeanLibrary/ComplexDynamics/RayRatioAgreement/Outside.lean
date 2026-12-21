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

theorem principal_far {r a b : ℂ} {δ : ℝ} (hd : 0 < δ) (ha : a ∈ ball r (δ/4)) (hb : b ∈ ball r (δ/4)) :
    ContinuousOn (fun z => Complex.log (pointRatio a b z)) (ball r δ)ᶜ ∧
      ∀ z ∈ (ball r δ)ᶜ, Complex.exp (Complex.log (pointRatio a b z)) = pointRatio a b z := by
  -- BEGIN PROOF
  have hb' : b ∈ ball r δ := ball_subset_ball (by linarith) hb
  exact wall_log (fun h => h hb') (fun z hz => ratio_near_one hd ha hb hz)
  -- END PROOF

end LeanLibrary.RayRatioAgreement

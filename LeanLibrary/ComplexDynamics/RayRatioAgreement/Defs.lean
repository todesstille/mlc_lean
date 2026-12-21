module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayRatioAgreement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument

def AgreesAway (K : Set ℂ) (r : ℂ) (R δ : ℝ) :=
  ∀ a ∈ ball r δ, ∀ b ∈ ball r δ, ∀ L : ℂ → ℂ,
    ContinuousOn L K → (∀ z ∈ K, Complex.exp (L z) = pointRatio a b z) →
    Tendsto L (Bornology.cobounded ℂ) (𝓝 0) →
      EqOn L (fun z => Complex.log (pointRatio a b z)) (K ∩ (ball r R)ᶜ)

end LeanLibrary.RayRatioAgreement

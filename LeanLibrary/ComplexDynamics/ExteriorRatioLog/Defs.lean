module

public import LeanLibrary.ComplexDynamics.ExactApproach.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

def NormalRatio (W : Set ℂ) (a b : ℂ) : Prop :=
  ∃ L : ℂ → ℂ, ContinuousOn L Wᶜ ∧
    (∀ z ∈ Wᶜ, Complex.exp (L z) = pointRatio a b z) ∧
    Tendsto L (Bornology.cobounded ℂ) (𝓝 0)

end LeanLibrary.ExteriorRatioLog

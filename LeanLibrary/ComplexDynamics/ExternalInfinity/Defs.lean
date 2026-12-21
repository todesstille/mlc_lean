module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Result
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

def inverseValue (g : ℂ → ℂ) (z : ℂ) := z / g z
def smallChart (g : ℂ → ℂ) : Prop :=
  ∃ V ∈ 𝓝 (0 : ℂ), InjOn (externalPoint g) V
def coversLarge (g : ℂ → ℂ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, R < ‖w‖ → w ∈ externalPoint g '' puncturedBall
def tendsLarge (g : ℂ → ℂ) : Prop :=
  ∀ M : ℝ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → M < ‖externalPoint g z‖

end LeanLibrary.ExternalInfinity

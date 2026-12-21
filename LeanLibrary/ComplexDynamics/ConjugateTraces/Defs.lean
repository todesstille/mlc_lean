module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ConjugateTraces

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent
open LeanLibrary.ReflectedParts

def ZeroTrace (p : ℂ → ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → Tendsto p (𝓝[unitBall] u) (𝓝 0)

def fillTrace (p : ℂ → ℝ) (z : ℂ) : ℝ := if ‖z‖ < 1 then p z else 0

def MatchingTraces (P Q : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 →
    Tendsto (fun z => P z - conj (Q z)) (𝓝[unitBall] u) (𝓝 0)

end LeanLibrary.ConjugateTraces

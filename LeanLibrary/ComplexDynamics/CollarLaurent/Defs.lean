module

public import LeanLibrary.ComplexDynamics.NonDividingAccess.Result
public import TauCeti.Analysis.Complex.Laurent.Expansion

@[expose] public section
noncomputable section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

structure SplitOn (F P N : ℂ → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  below : r < 1
  inner : AnalyticOnNhd ℂ P unitBall
  outer : AnalyticOnNhd ℂ N (closedBall 0 r)ᶜ
  limit : Tendsto N (cocompact ℂ) (𝓝 0)
  sum : ∀ z ∈ outerBand r, F z = P z + N z

def mirrorPoint (z : ℂ) := (conj z)⁻¹
def mirrorPart (N : ℂ → ℂ) (z : ℂ) := if z = 0 then 0 else conj (N (mirrorPoint z))

end LeanLibrary.CollarLaurent

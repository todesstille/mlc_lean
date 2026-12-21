module

public import LeanLibrary.ComplexDynamics.ConjugateTraces.Defs

public section

namespace LeanLibrary.ConjugateTraces

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent
open LeanLibrary.ReflectedParts

theorem constant_pair {P Q : ℂ → ℂ}
    (hd : ∃ c : ℂ, ∀ z ∈ unitBall, P z - Q z = c)
    (hs : ∃ c : ℂ, ∀ z ∈ unitBall, P z + Q z = c) :
    ∃ a b : ℂ, ∀ z ∈ unitBall, P z = a ∧ Q z = b := by
  -- BEGIN PROOF
  obtain ⟨d, hd⟩ := hd
  obtain ⟨s, hs⟩ := hs
  refine ⟨(d+s)/2, (s-d)/2, ?_⟩
  intro z hz
  constructor
  · rw [← hd z hz, ← hs z hz]
    ring
  · rw [← hd z hz, ← hs z hz]
    ring
  -- END PROOF

end LeanLibrary.ConjugateTraces

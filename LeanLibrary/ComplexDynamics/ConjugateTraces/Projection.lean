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

theorem open_projection {F : ℂ → ℂ} {π : ℂ → ℝ} (ha : AnalyticOnNhd ℂ F unitBall)
    (hp : IsOpenMap π) :
    (∃ c : ℂ, ∀ z ∈ unitBall, F z = c) ∨ IsOpen ((π ∘ F) '' unitBall) := by
  -- BEGIN PROOF
  have hc : IsPreconnected unitBall := isPreconnected_ball
  rcases ha.is_constant_or_isOpen hc with h | h
  · exact Or.inl h
  · right
    rw [Set.image_comp]
    exact hp _ (h unitBall Subset.rfl isOpen_ball)
  -- END PROOF

end LeanLibrary.ConjugateTraces

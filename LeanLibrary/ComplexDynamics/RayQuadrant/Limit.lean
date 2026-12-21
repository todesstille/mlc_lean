module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Defs

public section

namespace LeanLibrary.RayQuadrant

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

theorem limit_signs {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℕ → ℕ} (h : LocalLimit F a g)
    (hi : ∀ n : ℕ, radiusSigns (F n))
    (hd : ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) ∈ unitBall) : radiusSigns g := by
  -- BEGIN PROOF
  intro s hs
  have ht := h.converges (s : ℂ) (hd s ⟨hs.1.le, hs.2⟩)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  have him := Complex.continuous_im.continuousAt.tendsto.comp ht
  exact ⟨ge_of_tendsto hr (Eventually.of_forall fun n => (hi (a n) s hs).1),
    le_of_tendsto him (Eventually.of_forall fun n => (hi (a n) s hs).2)⟩
  -- END PROOF

end LeanLibrary.RayQuadrant

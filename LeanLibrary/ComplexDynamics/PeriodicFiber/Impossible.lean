module

public import LeanLibrary.ComplexDynamics.PeriodicFiber.Defs

public section

namespace LeanLibrary.PeriodicFiber

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait

theorem no_infinite_gap {S : Set ℂ} (hk : IsCompact S) {a : ℕ → ℂ} (ha : ∀ i, a i ∈ S) {δ : ℝ}
    (hd : 0 < δ) (hg : ∀ i j : ℕ, i ≠ j → δ ≤ dist (a i) (a j)) : False := by
  -- BEGIN PROOF
  obtain ⟨x, _, s, hs, hl⟩ := hk.tendsto_subseq ha
  have ht := hl.dist (hl.comp (tendsto_add_atTop_nat 1))
  have hb : ∀ᶠ n : ℕ in atTop, δ ≤ dist ((a ∘ s) n) (((a ∘ s) ∘ fun k => k + 1) n) :=
    Eventually.of_forall fun n => hg (s n) (s (n + 1)) (hs (Nat.lt_succ_self n)).ne
  have hle := ge_of_tendsto ht hb
  rw [dist_self] at hle
  exact (not_le_of_gt hd) hle
  -- END PROOF

end LeanLibrary.PeriodicFiber

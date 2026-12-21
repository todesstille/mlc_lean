module

public import LeanLibrary.ComplexDynamics.RayAvoidance.Defs

public section

namespace LeanLibrary.RayAvoidance

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants

theorem arc_disjoint {u c x : ℂ} {K : Set ℂ} {s : ℝ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hk : IsCompact K) (hn : Disjoint K (endTrace c u x)) (hs : 0 < s) (B : ℝ) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ t ∈ Icc s B, dynRay (seriesAt d) u t ∈ Kᶜ := by
  -- BEGIN PROOF
  refine arc_stability hu hc isCompact_Icc (fun _ ht => hs.trans_le ht.1) hk.isClosed.isOpen_compl ?_
  intro t ht hb
  exact Set.disjoint_left.mp hn hb (Set.mem_insert_of_mem _ ⟨t, hs.trans_le ht.1, rfl⟩)
  -- END PROOF

end LeanLibrary.RayAvoidance

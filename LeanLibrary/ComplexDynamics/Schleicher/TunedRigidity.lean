module

public import LeanLibrary.ComplexDynamics.Schleicher.PeriodicRigidity

/-! Triviality and local connectivity at all tuned dyadic tips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.CompactSides
open LeanLibrary.Tuning LeanLibrary.MandelbrotUniformization LeanLibrary.DiskRadical
open LeanLibrary.Tuning.Root LeanLibrary.HyperbolicComponents

variable {x : ℂ}

/-- The nonzero dyadic case survives arbitrary primitive and satellite
prefixes, including the exterior side of the attachment. -/
theorem tuned_dyadic_periodic (P : Root) (d : mandelbrotSet) (hd : (d:ℂ) ∈ dyadicTips) :
    periodicFiber (P.onM d) = {(P.onM d:ℂ)} := by
  by_cases h : P = cusp
  · obtain ⟨u,hu,hn,⟨n,he⟩,hl⟩ := hd
    rw [h,onM_unit,id_eq]
    exact dyadic_periodic_fiber hu hn he hl
  obtain ⟨Q,g,R,r,hp,hp',hq,hr,hg,hR⟩ := nested_tip_cuts h d hd
  have ht : (P.onM d:ℂ) ≠ P.point :=
    (show (P.onM d:ℂ) ∈ tunedTips P \ {P.point} from
      (tunedTips_other P).symm.subset ⟨d,hd,rfl⟩).2
  obtain ⟨u,hu,hn,⟨n,he⟩,hl⟩ := hd
  have hw := (frame h).wake
  have hs := (P.wake_action hw).mp (P.onM_spec d)
  apply periodic_rigidity h g r (P.onM d).2 (on_side h d ht) hg hR hq hr hp hp'
    (i := P.time*n)
  rw [← (frame h).length,iterate_mul]
  exact (dyadic_mark hw hs hu hn he hl n).mpr he

theorem nonroot_rigidity (P : Root) (ht : x ∈ tunedTips P) (hn : x ≠ P.point) :
    periodicFiber x = {x} ∧ fiber x = {x} ∧ ConnectedAtPoint mandelbrotSet x ∧
    ∀ u, ‖u‖ = 1 → ParameterLands u x → impression u = {x} ∧
      Tendsto mandelPoint (𝓝[puncturedBall] u) (𝓝 x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 u, impression v ⊆ ball x ε := by
  have hm := P.locus_subset (tunedTips_subset P ht)
  obtain ⟨d,hd,rfl⟩ := (tunedTips_other P).subset ⟨ht,hn⟩
  have hp := tuned_dyadic_periodic P d hd
  have hf := (fiber_subset_periodic hm).trans hp.subset
  exact ⟨hp,Subset.antisymm hf (singleton_subset_iff.mpr (mem_fiber hm)),
    local_at_trivial_fiber hm hf,fun _ hu hl => trivial_fiber_landing hu hl hf⟩

end LeanLibrary.Schleicher

module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem trace_above {p : ℕ} {b l : ℂ} (hl : ‖l‖ = 1)
    (hk : IsCompact (closure (traceSet p b)))
    (hs : SurjOn (mu p) (region p b) disk) :
    ∃ c, (c,l) ∈ closure (traceSet p b) := by
  -- BEGIN PROOF
  have hsub : disk ⊆ Prod.snd '' closure (traceSet p b) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := hs hu
    exact ⟨(x, mu p x), subset_closure (mem_image_of_mem _ hx), rfl⟩
  have hl' : l ∈ closure disk := by
    rw [disk, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, hl]
  obtain ⟨⟨c, u⟩, hcu, rfl⟩ := closure_minimal hsub (hk.image continuous_snd).isClosed hl'
  exact ⟨c, hcu⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension

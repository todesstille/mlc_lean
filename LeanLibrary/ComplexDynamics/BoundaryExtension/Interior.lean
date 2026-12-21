module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem transfer_interior {p : ℕ} {b : ℂ} {F g : ℂ → ℂ}
    (hg : Uniformizes p (region p b) g) (he : EqOn F g disk) :
    Uniformizes p (region p b) F := by
  -- BEGIN PROOF
  have hopen : IsOpen disk := isOpen_ball
  have hloc {l : ℂ} (hl : l ∈ disk) : F =ᶠ[𝓝 l] g :=
    he.eventuallyEq_of_mem (hopen.mem_nhds hl)
  refine ⟨hg.domain, hg.locus_subset, hg.forward, ?_, ?_, ?_,
    hg.analytic, ?_, hg.regular, ?_⟩
  · intro l hl
    simpa only [he hl] using hg.backward hl
  · intro x hx
    exact (he (hg.forward hx)).trans (hg.left hx)
  · intro l hl
    exact (congrArg (mu p) (he hl)).trans (hg.right hl)
  · exact fun l hl ↦ (hg.inverse l hl).congr (hloc hl).symm
  · intro l hl
    rw [(hloc hl).deriv_eq]
    exact hg.inverse_regular l hl
  -- END PROOF

end LeanLibrary.BoundaryExtension

module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem slice_agrees {p : ℕ} {b l : ℂ} {r : ℝ} {F g : ℂ → ℂ}
    (hg : Uniformizes p (region p b) g) (hr : 0 < r)
    (hm : MapsTo F (ball l r ∩ disk) (region p b))
    (he : ∀ u ∈ ball l r ∩ disk, mu p (F u) = u) :
    ∀ᶠ u in 𝓝 l, u ∈ disk → F u = g u := by
  -- BEGIN PROOF
  filter_upwards [ball_mem_nhds l hr] with u hu hd
  have hins : u ∈ ball l r ∩ disk := ⟨hu, hd⟩
  exact (hg.left (hm hins)).symm.trans (congrArg g (he u hins))
  -- END PROOF

end LeanLibrary.BoundaryExtension

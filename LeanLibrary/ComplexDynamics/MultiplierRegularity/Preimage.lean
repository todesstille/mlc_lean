module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem preimage_cut {c : ℂ} {p : ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ} {R t s : ℝ}
    (hr : quadraticMap c ⁻¹' closedBall 0 R ⊆ closedBall 0 R)
    (hm : MapsTo (quadraticMap c) (holes p z r t) (holes p z r s))
    (hk : IsCompact (cut p z r R s)) :
    IsCompact (quadraticMap c ⁻¹' cut p z r R s) ∧
      quadraticMap c ⁻¹' cut p z r R s ⊆ cut p z r R t := by
  -- BEGIN PROOF
  have hsub : quadraticMap c ⁻¹' cut p z r R s ⊆ cut p z r R t := by
    intro w hw
    change quadraticMap c w ∈ cut p z r R s at hw
    exact ⟨hr hw.1, fun hhole => hw.2 (hm hhole)⟩
  have hclosed := hk.isClosed.preimage (differentiable_quadraticMap c).continuous
  exact ⟨(isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed
    (fun _ hw => (hsub hw).1), hsub⟩
  -- END PROOF

end LeanLibrary.MultiplierRegularity

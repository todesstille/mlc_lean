module

public import LeanLibrary.ComplexDynamics.UniformRayEnds.Defs

public section

namespace LeanLibrary.UniformRayEnds

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ExternalEscape

theorem regular_sphere {n : ℕ} {c x y : ℂ} {ε : ℝ} (hf : (quadraticMap c)^[n] y = x)
    (hd : deriv ((quadraticMap c)^[n]) y ≠ 0) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ z ∈ sphere y r, (quadraticMap c)^[n] z ≠ x := by
  -- BEGIN PROOF
  have hs : ∀ᶠ z in 𝓝[≠] y, slope ((quadraticMap c)^[n]) y z ≠ 0 :=
    (iterate_differentiable n c y).hasDerivAt.tendsto_slope.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show deriv ((quadraticMap c)^[n]) y ∈
        ({0} : Set ℂ)ᶜ from hd))
  obtain ⟨r, hr, hr', hr''⟩ := circle_in_punctured hs he
  refine ⟨r, hr, hr', fun z hz hx => (hr'' z hz).2 ?_⟩
  exact slope_eq_zero_iff.mpr (hf.trans hx.symm)
  -- END PROOF

end LeanLibrary.UniformRayEnds

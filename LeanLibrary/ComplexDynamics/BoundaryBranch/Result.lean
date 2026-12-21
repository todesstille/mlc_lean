module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Piece
public import LeanLibrary.ComplexDynamics.BoundaryBranch.Germ
public import LeanLibrary.ComplexDynamics.BoundaryBranch.Extend
public import LeanLibrary.ComplexDynamics.BoundaryBranch.Match
public import LeanLibrary.ComplexDynamics.BoundaryBranch.Sample
public import LeanLibrary.ComplexDynamics.BoundaryBranch.Exact

public section
noncomputable section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem boundary_continuation {p : ℕ} {W : Set ℂ} {r x : ℂ}
    {f g : ℂ → ℂ} {P Z : ℝ → ℂ} (ho : IsOpen W) (hj : joinedNear Wᶜ r)
    (hf : AnalyticOnNhd ℂ f W) (hp : ∀ d ∈ W, IsPeriodicPt (quadraticMap d) p (f d))
    (hr : ∀ d ∈ W, 1 < ‖deriv ((quadraticMap d)^[p]) (f d)‖)
    (hg : FixedMark p r x g) (ht : Tendsto P (𝓝[>] 0) (𝓝 r))
    (hz : Tendsto Z (𝓝[>] 0) (𝓝 x))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), P t ∈ W ∧ f (P t) = Z t) :
    f =ᶠ[𝓝[W] r] g := by
  obtain ⟨U,hu,hg',hq⟩ := mark_nearby hg (dvd_refl p)
  obtain ⟨V,hv,_,hi⟩ := piece_near hj hu
  obtain ⟨a,ha,ha',ha''⟩ := sample_in_set ht hu hv (mark_along_path hg ht hz he hp)
  obtain ⟨S,hs,hi',hj'⟩ := hi a ha
  have hh := simple_period_germ ho ha.1 hf hp hr (hg' a ha') (hq a ha') ha''
  have he' := propagate_germ hf hg' hs hj' (hi' ha) hh
  filter_upwards [hv] with d hd
  exact he' (hi' hd)

end LeanLibrary.BoundaryBranch

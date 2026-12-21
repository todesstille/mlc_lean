module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Defs

public section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

theorem chart_germ {p : ℕ} {H : Set ℂ} {F G : ℂ → ℂ} {l : ℂ}
    (h : DiskChart p H F) (g : DiskChart p H G) (hl : l ∈ closedDisk) :
    F =ᶠ[𝓝 l] G := by
  -- BEGIN PROOF
  have he (u : ℂ) (hu : u ∈ disk) : F u = G u :=
    (g.inside.left (h.inside.backward hu)).symm.trans (congrArg G (h.inside.right hu))
  have hlNorm : ‖l‖ ≤ 1 := mem_closedBall_zero_iff.mp hl
  rcases hlNorm.eq_or_lt with heq | hlt
  · obtain ⟨U, _, hU, hF, _⟩ := h.holomorphic
    obtain ⟨V, _, hV, hG, _⟩ := g.holomorphic
    exact agree_at_circle heq (hF l (hU hl)) (hG l (hV hl)) (Eventually.of_forall he)
  · have hd : l ∈ disk := mem_ball_zero_iff.mpr hlt
    filter_upwards [(show IsOpen disk from isOpen_ball).mem_nhds hd] with u hu
    exact he u hu
  -- END PROOF

end LeanLibrary.MilnorUniformization

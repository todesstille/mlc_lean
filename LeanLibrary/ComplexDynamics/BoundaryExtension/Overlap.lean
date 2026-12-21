module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem analytic_overlap {l m z : ℂ} {r s : ℝ} {F G g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (ball l r)) (hh : AnalyticOnNhd ℂ G (ball m s))
    (he : EqOn F g (ball l r ∩ disk)) (he' : EqOn G g (ball m s ∩ disk))
    (hz : z ∈ ball l r ∩ ball m s) (hd : z ∈ disk) :
    EqOn F G (ball l r ∩ ball m s) := by
  -- BEGIN PROOF
  have hconn : IsPreconnected (ball l r ∩ ball m s) :=
    ((convex_ball l r).inter (convex_ball m s)).isPreconnected
  refine (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hh.mono inter_subset_right) hconn hz ?_
  have hDisk : IsOpen disk := isOpen_ball
  filter_upwards [isOpen_ball.mem_nhds hz.1, isOpen_ball.mem_nhds hz.2, hDisk.mem_nhds hd]
    with w hwL hwM hwD
  exact (he ⟨hwL, hwD⟩).trans (he' ⟨hwM, hwD⟩).symm
  -- END PROOF

end LeanLibrary.BoundaryExtension

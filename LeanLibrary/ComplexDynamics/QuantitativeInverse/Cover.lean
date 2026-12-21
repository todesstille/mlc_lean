module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem cover_image {v : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (ho : IsOpen (v '' ball (0 : ℂ) r))
    (hc : closure (v '' ball (0 : ℂ) r) ∩ ball (v 0) (r/2) ⊆ v '' ball (0 : ℂ) r) :
    ball (v 0) (r/2) ⊆ v '' ball (0 : ℂ) r := by
  -- BEGIN PROOF
  exact (convex_ball (v 0) (r / 2)).isPreconnected.subset_of_closure_inter_subset ho
    ⟨v 0, mem_ball_self (half_pos hr), ⟨0, mem_ball_self hr, rfl⟩⟩ hc
  -- END PROOF

end LeanLibrary.QuantitativeInverse

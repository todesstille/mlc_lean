module

public import LeanLibrary.ComplexDynamics.EscapePaths.Simple

public import LeanLibrary.ComplexDynamics.HornAttraction.Wall

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.HornContinuation LeanLibrary.HornRamification LeanLibrary.HornCovering

/-- The component containing the parabolic end, with critical value normalized to one. -/
def firstDomain := connectedComponentIn projected 0

theorem first_sheet : Sheet renorm firstDomain := by
  have h0 : (0 : ℂ) ∈ firstDomain := mem_connectedComponentIn (disk (mem_ball_self one_pos))
  have hs : firstDomain ⊆ projected := connectedComponentIn_subset _ _
  have ho : IsOpen firstDomain := projected_open.connectedComponentIn
  have ha := projected_analytic.mono hs
  refine ⟨ho,?_,h0,renorm_zero,ha,?_⟩
  · have hb := HornAttraction.inside (h := id) isPreconnected_connectedComponentIn
      continuousOn_id h0 (by simp) (fun _ hz => hs hz)
    exact (isBounded_ball (x := (0:ℂ)) (r := HornAttraction.wall)).subset
      fun z hz => by rw [mem_ball,dist_zero_right]; exact hb z hz
  · refine partial_cover ho values_open (fun h => h.1 rfl) ha
      (fun _ hx hh hd => hh.2 (only_value (hs hx) hd)) ?_
    intro U hU hC hV x hx hu
    obtain ⟨g,hg,hi,hm,he⟩ := lift_projected (g := id) hU hC analyticOnNhd_id
      (fun _ h => hV h) hu (hs hx) rfl
    refine ⟨g,hg,hi,?_,he⟩
    have hc := hC.isPreconnected.image g hg.continuousOn
    have hh := hc.subset_connectedComponentIn (F := projected) (mem_image_of_mem g hu)
      (image_subset_iff.mpr (fun _ h => Or.inr (hm h)))
    rw [hi,← connectedComponentIn_eq hx] at hh
    exact image_subset_iff.mp hh

theorem first_horn_simple {k : ℕ} {v : ℂ} (h : Exit renorm firstDomain k v) :
    deriv (mark renorm k) v ≠ 0 := h.simple first_sheet

end LeanLibrary.EscapePaths

module

public import LeanLibrary.ComplexDynamics.Schleicher.PairLog

/-! The two sides of an arbitrary co-landing pair. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.WakeBoundary
open LeanLibrary.Tuning.Root LeanLibrary.GapParameters LeanLibrary.CommonParameterTip
open LeanLibrary.PeriodicParameterLanding LeanLibrary.Tuning.CriticalRay
open LeanLibrary.ExteriorWitness LeanLibrary.PairComplement LeanLibrary.WindowFrontier

variable {x y z u v r : ℂ}
variable {α β : ℝ} {a : ℂ}
variable {K : Set ℂ}
variable {l t p : ℝ}

private theorem trace_component (hu : ‖u‖ = 1) (hl : ParameterLands u x) (hn : x ≠ r)
    (ha : direction α ≠ u) (hb : direction β ≠ u) (hr : r ∈ mandelbrotSet) :
    parameterTrace u ⊆ connectedComponentIn (wakeBoundary α β r)ᶜ x := by
  have hc : IsPreconnected (parameterTrace u) :=
    isPreconnected_Ioi.image _ (parameter_ray_continuous hu)
  have he : IsPreconnected (closedTrace u x) :=
    hc.subset_closure (subset_insert _ _) (insert_subset (trace_tip hl) subset_closure)
  refine (subset_insert _ _).trans (he.subset_connectedComponentIn (mem_insert _ _) ?_)
  rintro z (h|h)
  · rw [show z = x from h]
    exact fun ht => ht.elim (away_from_trace (direction_norm _) (tip_member hu hl) hn)
      (away_from_trace (direction_norm _) (tip_member hu hl) hn)
  have hz := trace_phase hu h
  obtain ⟨t,ht,rfl⟩ := h
  rw [phase_off_pair (parameter_ray_coord hu ht).1 hr,hz]
  exact ⟨ha,hb⟩

/-- Landing points from opposite angular intervals are separated
by a co-landing pair, without any condition on its periods. -/
theorem arc_separation (ha : ParameterLands (direction α) r)
    (hb : ParameterLands (direction β) r) (ht : β < α+1)
    (hu : u ∈ gapArc α β) (hx : ParameterLands u x) (hn : x ≠ r)
    (hv : ‖v‖ = 1) (hy : ParameterLands v y) (hm : y ≠ r) (ho : v ∉ gapArc α β) :
    y ∉ connectedComponentIn (wakeBoundary α β r)ᶜ x := by
  intro hh
  have hr := tip_member (direction_norm _) ha
  have h₁ : direction α ≠ v := fun e => hm (parameter_landing_unique hy (e ▸ ha))
  have h₂ : direction β ≠ v := fun e => hm (parameter_landing_unique hy (e ▸ hb))
  obtain ⟨p,hp,rfl,hq⟩ := lift_off_ends hv h₁ h₂
  have hpp : β < p := lt_of_not_ge fun h => ho ⟨p,⟨hp.1,h.lt_of_ne hq⟩,rfl⟩
  obtain ⟨l,hl,rfl⟩ := hu
  have he := trace_component (direction_norm l) hx hn
    (arc_end_distinct hl.1 (hl.2.trans ht))
    (arc_end_distinct hl.2 (by linarith [hl.1])).symm hr (loop_data l).2.2
  have he' := trace_component hv hy hm h₁ h₂ hr (loop_data p).2.2
  rw [← connectedComponentIn_eq hh] at he'
  have hc : IsConnected (connectedComponentIn (wakeBoundary α β r)ᶜ x) :=
    ⟨⟨_,he⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨K,hK,hcK,hi,hx',hy'⟩ :=
    compact_path (boundary_closed ha hb).isOpen_compl.connectedComponentIn hc he he'
  exact probes_apart ha hb hl ⟨hpp,hp.2⟩ hK hcK (hi.trans (connectedComponentIn_subset _ _)) hx' hy'

end LeanLibrary.Schleicher

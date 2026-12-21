module

public import LeanLibrary.ComplexDynamics.Schleicher.OrbitRigidity

/-! Avoidance of an open sector by the entire limiting orbit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.GreenContinuity LeanLibrary.ClosedWake LeanLibrary.Tuning.Root
open LeanLibrary.OrbitCut LeanLibrary.MovingReturnBoundary LeanLibrary.OrientedSectors
open LeanLibrary.CyclicSectors LeanLibrary.TowerCriticalVisits

variable {z u : ℂ} {Q : Root} {c : ℂ} {i : ℕ} {k : ℕ}

private theorem avoid_patch (g : Q ≠ cusp) (h : CriticalAccess c u)
    (ht : c ∈ side g) (ho : ∀ j : ℕ, (quadraticMap c)^[i+j] c ∉ criticalSector g c)
    (hn : ∀ j : ℕ, (quadraticMap c)^[i+j] c ≠ vertex g c) :
    ∃ U ∈ 𝓝 c, ∀ d ∈ patch (periodicFiber c) c U, d ∈ side g ∧
      ∀ j : ℕ, (quadraticMap d)^[i+j] d ∉ criticalSector g d := by
  let V := {d | d ∈ periodicFiber c → (∃ v, CriticalAccess d v) → d = c}
  let U := V ∩ side g
  have hu : U ∈ 𝓝 c := inter_mem h.isolated ((wake_open (frame g).wake).mem_nhds ht)
  let L := patch (periodicFiber c) c U
  have hi : L ⊆ periodicFiber c ∩ U := connectedComponentIn_subset _ _
  have hx : c ∈ L := mem_connectedComponentIn ⟨mem_periodic h.1,mem_of_mem_nhds hu⟩
  have hg := vertex_gap g h.1 ht
  refine ⟨U,hu,fun d hd => ⟨(hi hd).2.2,fun j hj => ho j ?_⟩⟩
  have ha : Continuous (fun z : ℂ => (quadraticMap z)^[i+j] z) :=
    (orbit_joint _).comp (continuous_id.prodMk continuous_id)
  apply (sector_itinerary (Y := vertex g) (C := L) isPreconnected_connectedComponentIn
    (fun z hz => (hi hz).1.1) (direction_width hg.lower hg.upper) ha _ hx hd).mpr hj
  intro z hz
  obtain ⟨hf,hs,hh⟩ := hi hz
  obtain ⟨_,_,G⟩ := return_at_mark (frame g).wake hf.1 hh
  obtain ⟨hl,hr⟩ := outer_control G
  refine ⟨G.gap.landing,hl,hr,cycle_filled hf.1 _,fun he => ?_⟩
  have hp : IsPeriodicPt (quadraticMap z) ((frame g).m+1) ((quadraticMap z)^[i+j] z) := by
    rw [he]
    unfold IsPeriodicPt IsFixedPt
    rw [iterate_succ_apply']
    exact return_tip G.gap
  have he' : z = c := hs hf (CriticalAccess.of_repelling hf.1 (Nat.succ_pos _) hp
    (by rw [he]; exact G.repels))
  exact hn j (he' ▸ he)

/-- There is no uniform orbit bound in the input neighborhood.
The finite critical collision test suffices at all times. -/
theorem orbit_avoids (g : Q ≠ cusp) (h : CriticalAccess c u)
    (ht : c ∈ side g) (ho : ∀ j : ℕ, (quadraticMap c)^[i+j] c ∉ criticalSector g c)
    (hn : ∀ j : ℕ, (quadraticMap c)^[i+j] c ≠ vertex g c)
    (hz : z ∈ orbitContinuum c (periodicFiber c) i k) (j : ℕ) :
    (quadraticMap c)^[j] z ∉ criticalSector g c := by
  intro he
  obtain ⟨U,hu,hm⟩ := avoid_patch g h ht ho hn
  obtain ⟨_,_,G⟩ := return_at_mark (frame g).wake h.1 ht
  obtain ⟨hl,hr⟩ := outer_control G
  obtain ⟨K,hK,hs⟩ := sector_buffer h.1 G.gap.landing
    (direction_width G.gap.lower G.gap.upper) hl hr he
  have hh := mem_closure_iff_frequently.mp (mem_iInter₂.mp (orbit_mem hz) U hu)
  have ha := ((orbit_joint j).tendsto (c,z)).eventually (eventually_mem_set.mpr hK)
  have hb := (continuous_fst.tendsto (c,z)).eventually (eventually_nhdsWithin_iff.mp hs)
  obtain ⟨p,hp,hk,hs'⟩ := (hh.and_eventually (ha.and hb)).exists
  obtain ⟨n,d,hd,rfl⟩ := mem_iUnion.mp hp
  have hc : d ∈ periodicFiber c ∩ U := connectedComponentIn_subset _ _ hd
  apply (hm d hd).2 (k*n+j)
  rw [← add_assoc,add_comm (i+k*n) j,iterate_add_apply]
  exact hs' hc.1.1 _ (vertex_gap g hc.1.1 (hm d hd).1).landing hk

end LeanLibrary.Schleicher

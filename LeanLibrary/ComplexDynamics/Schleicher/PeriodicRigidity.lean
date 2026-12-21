module

public import LeanLibrary.ComplexDynamics.Schleicher.GapBarrier

/-! Rigidity for a connected survivor of a periodic cut. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root LeanLibrary.OrbitCut
open LeanLibrary.TrappedReturn LeanLibrary.CanonicalRays LeanLibrary.Tuning.CriticalRay
open LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedRay LeanLibrary.ExternalApproximants
open LeanLibrary.TowerCriticalVisits LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.NestedWakes

variable {x u : ℂ} {P Q R : Root} {α β : ℝ} {c w : ℂ} {m : ℕ} {K : Set ℂ} {i : ℕ} {k : ℕ}

/-- A compact connected survivor through an accessible periodic
point cannot spread across the dynamical plane if its forward orbit
misses the vertex and the periodic point stays outside the cut. -/
theorem survivor_singleton (hc : c ∈ mandelbrotSet)
    (h : CharacteristicGap c (seriesAt c) x α β m)
    (hw : RayEnd c (seriesAt c) u w) (hp : 0 < k) (he : IsPeriodicPt (quadraticMap c) k w)
    (hk : IsCompact K) (ht : IsPreconnected K) (hi : K ⊆ filled c) (hw' : w ∈ K)
    (hf : MapsTo ((quadraticMap c)^[k]) K K)
    (hn : ∀ z ∈ K, ∀ j : ℕ, (quadraticMap c)^[j] z ≠ x)
    (ho : ∀ j, (quadraticMap c)^[j] w ∉ characteristicSector (seriesAt c) x α β) :
    K ⊆ {w} := by
  obtain ⟨V,hV,hsub,hu,ha⟩ := gap_barrier hc h
  have hs (j : ℕ) : MapsTo ((quadraticMap c)^[j]) K V := by
    intro z hz
    refine ha _ ((filled_iter_iff c z j).mpr (hi hz)) (fun l => ?_)
    rw [← iterate_add_apply]
    exact hn z hz _
  have hx := inverse_itinerary h hsub hu ht hw' hs ho k
  rw [he.eq] at hx
  obtain ⟨G,hG,hm,hr,hl⟩ := hx
  have hi' : K ⊆ connectedComponentIn V w :=
    ht.subset_connectedComponentIn hw' (fun z hz => hs 0 hz)
  have he' : (connectedComponentIn V w \ filled c).Nonempty := by
    have hh := hw.landing.eventually
      (eventually_mem_set.mpr (hV.connectedComponentIn.mem_nhds (hi' hw')))
    obtain ⟨t,ht,hy⟩ := (eventually_mem_nhdsWithin.and hh).exists
    exact ⟨_,hy,outside_iff.mp ((chosen_chart hc).bijective.mapsTo (ray_arg hw.unit ht).1)⟩
  obtain ⟨b,hb⟩ := return_trapping hp hm hr hG hl hV.connectedComponentIn
    isPreconnected_connectedComponentIn he'
  have heq : ∀ z ∈ K, z = b :=
    fun z hz => hb hk hi' z (fun n => ⟨hf.iterate n hz,hf.iterate n hz⟩)
  exact fun z hz => (heq z hz).trans (heq w hw').symm

/-- Two cuts with increasing periods beyond a marked critical
collision. The first excludes visits to an open sector. The second
supplies a closed cut strictly inside that excluded region. -/
theorem periodic_rigidity (h : P ≠ cusp) (g : Q ≠ cusp) (r : R ≠ cusp)
    (hc : c ∈ mandelbrotSet) (ha : c ∈ side h) (hb : c ∈ side g) (hd : c ∈ side r)
    (hq : Q.point ∈ side h) (hr : R.point ∈ side g)
    (hp : P.time < Q.time) (hp' : Q.time < R.time)
    (he : (quadraticMap c)^[i] c = vertex h c) :
    periodicFiber c = {c} := by
  have hw := vertex_gap h hc ha
  have hw' := vertex_gap r hc hd
  have hpw : IsPeriodicPt (quadraticMap c) P.time ((quadraticMap c)^[i] c) := by
    rw [he,← (frame h).length]
    unfold IsPeriodicPt IsFixedPt
    rw [iterate_succ_apply']
    exact return_tip hw
  have hdw : 1 < ‖deriv ((quadraticMap c)^[P.time]) ((quadraticMap c)^[i] c)‖ := by
    rw [he,← (frame h).length]
    obtain ⟨_,_,G⟩ := return_at_mark (frame h).wake hc ha
    exact G.repels
  obtain ⟨u,hu⟩ := CriticalAccess.of_repelling hc P.positive hpw hdw
  have hi : periodicFiber c ⊆ mandelbrotSet := fun _ hz => hz.1
  apply orbit_rigidity hi (mem_periodic hc) (periodic_connected hc)
    (periodic_compact hc) P.positive hpw hdw
  let K := orbitContinuum c (periodicFiber c) i P.time
  have hk : IsCompact K := (graph_compact hi).image continuous_snd
  have hK : IsConnected K := (graph_connected hi (mem_periodic hc) hpw).image _
    continuous_snd.continuousOn
  have hh : (quadraticMap c)^[i] c ∈ K := ⟨_,graph_center (mem_periodic hc),rfl⟩
  rw [he] at hh ⊢
  have ho : ∀ j : ℕ, (quadraticMap c)^[i+j] c ∉ criticalSector g c := by
    intro j
    rw [add_comm,iterate_add_apply,he]
    exact vertex_outside h g hc ha hb hp hq j
  have hn : ∀ j : ℕ, (quadraticMap c)^[i+j] c ≠ vertex g c := by
    intro j
    rw [add_comm,iterate_add_apply,he]
    exact vertex_distinct h g hc ha hb hp j
  rw [he] at hpw
  apply survivor_singleton hc hw' hw.landing.left P.positive hpw hk hK.2
    (fun _ hz => orbit_filled hi hz) hh orbit_invariant
  · intro z hz j hj
    exact orbit_avoids g hu hb ho hn hz j (hj.symm ▸ vertex_inside g r hc hb hd hp' hr)
  have hq' := (wake_nesting (frame h).wake (frame g).wake hq) (subset_closure hr)
  exact vertex_outside h r hc ha hd (hp.trans hp') hq'

end LeanLibrary.Schleicher

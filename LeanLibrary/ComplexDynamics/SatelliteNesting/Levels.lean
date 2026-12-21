module

public import LeanLibrary.ComplexDynamics.SatelliteNesting.Root

/-!
# Nesting of satellite orbit loci
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.CharacteristicGap LeanLibrary.ClosedReturnMap
open LeanLibrary.ClosedWake LeanLibrary.ConstantPortrait LeanLibrary.CriticalSymmetry
open LeanLibrary.ExteriorLogarithm LeanLibrary.FourRayReturn LeanLibrary.HyperbolicComponents
open LeanLibrary.InteriorRooms LeanLibrary.MarkedWake LeanLibrary.MilnorGeometry
open LeanLibrary.MovingReturnBoundary LeanLibrary.NestedWakes LeanLibrary.PeriodicLanding
open LeanLibrary.ProperComponent LeanLibrary.RationalLanding LeanLibrary.ReturnLocus
open LeanLibrary.TowerCriticalVisits LeanLibrary.TrappedReturn LeanLibrary.WakePeriods

variable {c x y r : ℂ} {m : ℕ} {a b : ℝ} {U A : Set ℂ}
variable {n : ℕ} {K : Set ℂ}
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {v w : ℂ} {D V : Set ℂ}

/-! ## The child vertex throughout its closed wake -/

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.SatelliteSector
open LeanLibrary.WakeBoundary LeanLibrary.ReturnMembership LeanLibrary.JuliaExpansion
open LeanLibrary.OrbitCut LeanLibrary.FilledSector LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {v w : ℂ} {D V : Set ℂ}

theorem root_body (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    roots i ∈ sectorBody S i :=
  (return_locus_compact (S i).data.wake).2.1 (return_locus_compact (S i).data.wake).2.2

theorem level_capture (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    closure (H (i+1)) ⊆ levelLocus S i :=
  component_capture (S i).data.root (S i).data.wake ((S i).data.portrait _ (root_body S i))

theorem next_in_level (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    roots (i+1) ∈ levelLocus S i :=
  level_capture S i (h.attaches (i+1)).2.1.1

theorem cut_clear (k : ClosedReturn c (seriesAt c) x a b m U y)
    (hw : w ∈ interior (filled c)) : w ∉ frontier U := by
  intro hf
  have hh : w ∈ frontier U ∩ filled c := ⟨hf,interior_subset hw⟩
  rw [LeanLibrary.FourRayReturn.filled_tips k.gap k.result] at hh
  have hx : x ∈ juliaBoundary c := by
    rw [boundary_julia]
    exact landing_julia k.gap.landing.left.chart.toExternalSeries k.gap.landing.left.unit
      k.gap.landing.left.landing
  apply hx.2
  rcases hh with he | he
  · exact (show w = x from he) ▸ hw
  · have hm := (interior_forward c).iterate (m+1) hw
    rw [show w = y from he,k.result.preimage] at hm
    exact hm

theorem parent_at_root (k : ClosedReturn c (seriesAt c) x a b m U y)
    (hw : c ∈ closure U) {d e : ℝ} {l : ℕ} (ht : WakeData d e l c)
    (hg : CharacteristicGap c (seriesAt c) v d e l) : v ∈ closure U := by
  obtain ⟨W,z,g⟩ := closed_return_exists hg
  obtain ⟨B,hB,hc,_,hb,_⟩ := root_room g (root_time ht hg)
  have hd : Disjoint B (frontier U) :=
    disjoint_left.mpr fun _ hz => cut_clear k ((room_interior hB).1 hz)
  have hi : c ∈ U := by
    by_contra hn
    exact disjoint_left.mp hd hc (k.result.degree.source.frontier_eq.symm ▸ ⟨hw,hn⟩)
  exact closure_mono (side_enters hB.connected.isPreconnected k.result.degree.source hd
    ⟨c,hc,hi⟩) hb

def InPiece (a b : ℝ) (m : ℕ) (f : ℂ → ℂ) (d : ℂ) : Prop :=
  ∃ x y U, MarkedReturn d a b m x y U ∧ f d ∈ closure U

theorem in_piece_iff (k : MarkedReturn c a b m x y U) (f : ℂ → ℂ) :
    InPiece a b m f c ↔ f c ∈ closure U := by
  constructor
  · rintro ⟨v,w,V,g,hg⟩
    rwa [single_return_piece k g]
  · exact fun hz => ⟨_,_,_,k,hz⟩

theorem continue_piece (hw : WakeData a b m r) (hs : IsPreconnected A)
    (hi : A ⊆ mandelbrotSet ∩ openWake a b r)
    {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f A)
    (hn : ∀ d ∈ A, ∀ x y U, MarkedReturn d a b m x y U → f d ∉ frontier U)
    (h0 : w ∈ A) (he : InPiece a b m f w) :
    ∀ d ∈ A, InPiece a b m f d := by
  let T := InPiece a b m f
  have hl : ∀ d ∈ A, ∀ᶠ z in 𝓝[A] d, T d ↔ T z := by
    intro d hd
    obtain ⟨v,V,k⟩ := return_at_mark hw (hi hd).1 (hi hd).2
    have hh := stable_membership k (ha d hd).continuousAt (hn _ hd _ _ _ k)
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono (nhdsWithin_mono d (hi.trans inter_subset_left))]
      with z hz ht
    obtain ⟨t,W,g⟩ := return_at_mark hw (hi hz).1 (hi hz).2
    exact ((in_piece_iff k f).trans (ht _ _ _ g).2.symm).trans (in_piece_iff g f).symm
  exact fun _ hd => (constant_on_subtype (P := T) hs (clopen_on_subtype (local_on_subtype hl)) h0 hd).mp he

theorem body_branch (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    sectorBody S i ⊆ insert (roots i) (sectorOpen S i) := by
  unfold sectorBody sectorOpen
  rw [wake_formula (S i).data.wake]
  exact insert_subset_insert inter_subset_right

theorem parent_period (S : ∀ i, LevelSector p H θ roots i)
    (hd : c ∈ sectorOpen S i) (k : MarkedReturn c (S i).a (S i).b (S i).m x y U) :
    minimalPeriod (quadraticMap c) x = p i := by
  have he := (S i).data.branch.label hd
  have hh := (S i).data.branch.exactPeriod c (Or.inr hd)
  rw [he] at hh
  have hk : x = wakeMark (S i).a c := by
    obtain ⟨_,_,g⟩ := return_at_mark (S i).data.wake k.gap.landing.parameter hd
    exact landing_unique k.gap.landing.left.landing g.gap.landing.left.landing
  rwa [hk]

theorem next_period (S : ∀ i, LevelSector p H θ roots i)
    (hd : c ∈ sectorBody S (i+1)) :
    minimalPeriod (quadraticMap c) ((S (i+1)).f c) = (S i).m + 1 :=
  ((S (i+1)).data.branch.exactPeriod c (body_branch S _ hd)).trans (S i).length

theorem next_clear (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (hd : c ∈ sectorBody S (i+1))
    (k : MarkedReturn c (S i).a (S i).b (S i).m x y U) :
    (S (i+1)).f c ∉ frontier U := by
  have hp := parent_period S (deeper_body h S (Nat.lt_succ_self i) hd).2 k
  have ht := next_period S hd
  have hv := (base_point ((S (i+1)).data.portrait c hd)).2
  intro hf
  have hh : (S (i+1)).f c ∈ frontier U ∩ filled c := ⟨hf,hv⟩
  rw [LeanLibrary.FourRayReturn.filled_tips k.gap k.piece] at hh
  have he : (S (i+1)).f c = x := by
    rcases hh with hh | hh
    · exact hh
    · have hfix : (quadraticMap c)^[(S i).m+1] ((S (i+1)).f c) = (S (i+1)).f c :=
        (isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq ht)).eq
      exact hfix.symm.trans ((congrArg _ (show (S (i+1)).f c = y from hh)).trans k.piece.preimage)
  rw [he,hp] at ht
  exact (S i).data.short.ne ht

/-- This conclusion applies on the whole closed child wake, including
parameters that fail the child orbit test. -/
theorem child_vertex (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (hd : c ∈ sectorBody S (i+1))
    (k : MarkedReturn c (S i).a (S i).b (S i).m x y U) : (S (i+1)).f c ∈ U := by
  have hi := deeper_body h S (Nat.lt_succ_self i)
  have h0 := root_body S (i+1)
  have hw := (S i).data.wake
  have he : InPiece (S i).a (S i).b (S i).m (S (i+1)).f c := by
    refine continue_piece hw (closed_wake_continuum (S (i+1)).data.wake).2.isPreconnected hi
      ((S (i+1)).data.branch.analytic.mono (body_branch S _)) (fun _ hz _ _ _ g => next_clear h S hz g)
      h0 ?_ c hd
    obtain ⟨_,_,_,_,G⟩ := milnor_geometry hw (hi h0).1 (hi h0).2
    have hh := (G.tests hw (hi h0).2).1.mp (next_in_level h S i)
    exact (in_piece_iff G.marked _).mpr (parent_at_root G.piece (trapped_inside hh)
      (S (i+1)).data.wake ((S (i+1)).data.portrait _ h0))

  by_contra hn
  exact next_clear h S hd k (k.piece.degree.source.frontier_eq.symm ▸ ⟨(in_piece_iff k _).mp he,hn⟩)

/-! ## Dynamical and parameter nesting -/

open LeanLibrary.ReturnIntersection LeanLibrary.CriticalRenormalization
open LeanLibrary.DecreasingContinua LeanLibrary.SimplePhases

/-- A fixed point of F reached from a set invariant under an iterate of F
already belongs to that set. -/
theorem hit_fixed {F : ℂ → ℂ} {j d : ℕ} (hd : 0 < d) (hi : MapsTo (F^[d]) K K)
    (hx : F x = x) (hz : w ∈ K) (he : F^[j] w = x) : x ∈ K := by
  have hn : j ≤ d * j := Nat.le_mul_of_pos_left j hd
  have hh : F^[d*j] w ∈ K := by rw [iterate_mul]; exact hi.iterate j hz
  rw [← Nat.sub_add_cancel hn,iterate_add_apply,he,
    (show IsFixedPt F x from hx).iterate (d*j-j) |>.eq] at hh
  exact hh

/-- All F-translates of the child's critical-value phase stay strictly
inside the parent four-ray piece. The common point v anchors every translate. -/
theorem carry_phases (k : ClosedReturn c (seriesAt c) x a b m U y)
    (hp : minimalPeriod (quadraticMap c) x < m+1)
    (hK : PhaseCycle c K n v) (hs : IsConnected K)
    (hn : m+1 ∣ n) (hl : m+1 < n)
    (hv : minimalPeriod (quadraticMap c) v = m+1)
    (hu : v ∈ U) (hi : K ⊆ filled c) :
    ∀ j : ℕ, ((quadraticMap c)^[m+1])^[j] '' K ⊆ U := by
  let F := (quadraticMap c)^[m+1]
  have hx : F x = x := (trapped_cycle k).fixed
  have hpos : 0 < minimalPeriod (quadraticMap c) x :=
    (show IsPeriodicPt (quadraticMap c) (m+1) x from hx).minimalPeriod_pos (Nat.succ_pos m)
  have he : x ∉ K := by
    intro hh
    have H := hK.initial _ hpos (hp.trans hl) ⟨hh,x,hh,(isPeriodicPt_minimalPeriod _ _).eq⟩
    exact hp.ne ((congrArg (minimalPeriod (quadraticMap c)) (show x = v from H)).trans hv)
  obtain ⟨d,rfl⟩ := hn
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hl; omega)
  have ht : MapsTo (F^[d]) K K := by
    unfold F
    rw [← iterate_mul]
    exact image_subset_iff.mp hK.onto.subset
  have hw : IsFixedPt F v := (isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq hv)).eq
  intro j
  have H := (hs.image (F^[j]) (continuous_quadratic_iterate c (m+1) |>.iterate j).continuousOn)
  apply side_enters H.isPreconnected k.result.degree.source _ ⟨v,⟨v,hK.vertex,(hw.iterate j).eq⟩,hu⟩
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ hf
  have hfill : F^[j] z ∈ filled c := by
    unfold F
    rw [← iterate_mul]
    exact (filled_iter_iff c z _).mpr (hi hz)
  have hh : F^[j] z ∈ frontier U ∩ filled c := ⟨hf,hfill⟩
  rw [filled_tips k.gap k.result] at hh
  apply he
  rcases hh with hh | hh
  · exact hit_fixed hd ht hx hz hh
  · apply hit_fixed (j := j+1) hd ht hx hz
    rw [iterate_succ_apply',show F^[j] z = y from hh]
    exact k.result.preimage

/-- The little filled sets nest on the actual marked dynamical plane. -/
theorem dynamical_nesting (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (hd : c ∈ sectorBody S (i+1))
    (G : Geometry c (S i).a (S i).b (S i).m x y U D V)
    {Y W B : Set ℂ} (G' : Geometry c (S (i+1)).a (S (i+1)).b (S (i+1)).m
      ((S (i+1)).f c) w Y W B) (hc : c ∈ trapped c ((S (i+1)).m + 1) Y) :
    ∀ j : ℕ, ((quadraticMap c)^[p (i+1)])^[j] '' trapped c (p (i+2)) Y ⊆
      U ∩ trapped c (p (i+1)) U := by
  have hp := parent_period S (deeper_body h S (Nat.lt_succ_self i) hd).2 G.marked
  have hg := all_strict h (all_positive h) (Nat.lt_succ_self (i+1))
  have he := h.periods (i+1)
  rw [(S i).length,(S (i+1)).length] at he hg ⊢
  have Ht := carry_phases G.piece (hp.trans_lt (S i).data.short)
    (trapped_cycle G'.piece) (trapped_connected G'.piece hc) ⟨_,he⟩ hg
    (next_period S hd) (child_vertex h S hd G.marked) (fun _ hz => hz.1)
  rintro j _ ⟨z,hz,rfl⟩
  refine ⟨Ht j (mem_image_of_mem _ hz), ?_, fun l => ?_⟩
  · rw [← iterate_mul]
    exact (filled_iter_iff c z _).mpr hz.1
  · rw [← iterate_add_apply]
    exact subset_closure (Ht (l+j) (mem_image_of_mem _ hz))

theorem level_step (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    levelLocus S (i+1) ⊆ levelLocus S i := by
  intro c hc
  by_cases he : c = roots (i+1)
  · exact he.symm ▸ next_in_level h S i
  have hw := (S (i+1)).data.wake
  have hd := (return_locus_compact hw).2.1 hc
  have hi := deeper_body h S (Nat.lt_succ_self i) hd
  have ht := hd
  rw [wake_formula hw] at ht
  have ho := (ht.resolve_left he).2
  obtain ⟨_,_,_,_,G⟩ := milnor_geometry (S i).data.wake hi.1 hi.2
  obtain ⟨_,Y,_,_,G'⟩ := milnor_geometry hw hi.1 ho
  rw [← (S (i+1)).data.branch.label ho] at G'
  have hy := (G'.tests hw ho).1.mp hc
  have Ht := dynamical_nesting h S hd G G' hy 0
  rw [iterate_zero,image_id,(S i).length,(S (i+1)).length] at Ht
  exact (G.tests (S i).data.wake hi.2).1.mpr (Ht hy).2

theorem level_nesting (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) : Antitone (levelLocus S) :=
  antitone_nat_of_succ_le (level_step h S)

theorem tower_exists_parameter (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) :
    ∃ c ∈ wakeLimit S, ∀ i, c ∈ levelLocus S i ∧ SimplyRenormalizable (p (i+1)) c := by
  obtain ⟨c,hc⟩ := nested_nonempty (level_nesting h S) (fun i =>
    (return_locus_compact (S i).data.wake).1) (fun i => ⟨_,(return_locus_compact (S i).data.wake).2.2⟩)
  have ht := mem_iInter.mp hc
  exact ⟨c,all_in_wakes S ht,fun i => ⟨ht i,tower_simply_renormalizable h S ht i⟩⟩

end LeanLibrary.SatelliteNesting

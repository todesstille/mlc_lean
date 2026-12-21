module

public import LeanLibrary.ComplexDynamics.SimplePhases.Result
public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Result
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Result

/-!
# The geometry of Milnor's return in the open wake

Milnor, *Periodic orbits, external rays and the Mandelbrot set*, §8, Lemma 8.1
through the paragraph before straightening. We work inside the Mandelbrot set.
The ray period is `m+1`. The period of the marked point can be smaller.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.MilnorGeometry

open Complex Set Function Filter Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalPotential LeanLibrary.ExternalUniformization
open LeanLibrary.DynamicalRays LeanLibrary.SectorProbe LeanLibrary.SectorTruncation
open LeanLibrary.SectorComponents LeanLibrary.SectorFrontier LeanLibrary.OrbitCut
open LeanLibrary.ConnectedSublevel LeanLibrary.FiniteBoundary LeanLibrary.ReturnHeights
open LeanLibrary.MandelbrotConnected LeanLibrary.SectorCollars LeanLibrary.DecreasingContinua
open LeanLibrary.FilledSector LeanLibrary.ClosedWake LeanLibrary.CharacteristicGap

variable {g : ℂ → ℂ} {c x y r : ℂ} {m : ℕ} {a b : ℝ} {U : Set ℂ}

/-- A positive equipotential is the continuous image of all angles. -/
theorem connected_equipotential (h : ExteriorChart c g) {t : ℝ} (ht : 0 < t) :
    IsConnected (levelPart univ (potential c) t) := by
  have he : levelPart univ (potential c) t =
      (fun s => dynRay g (direction s) t) '' univ := by
    ext z
    constructor
    · rintro ⟨_, hz⟩
      change potential c z = t at hz
      have ho : z ∈ outside c := outside_iff.mpr fun hf =>
        ht.ne ((potential_zero.mpr hf).symm.trans hz)
      rw [outside_parameterization h] at ho
      obtain ⟨⟨s,u⟩, ⟨_,hu⟩, he⟩ := ho
      change dynRay g (direction s) u = z at he
      have hut := (ray_exact_height h s hu).symm.trans ((congrArg (potential c) he).trans hz)
      exact ⟨s, mem_univ _, hut ▸ he⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨mem_univ _, ray_exact_height h s ht⟩
  rw [he]
  exact isConnected_univ.image _ (angle_continuity h ht).continuousOn

/-- Connectedness of the full filled Julia set, before imposing any return test. -/
theorem connected_filled (h : ExteriorChart c g) : IsConnected (filled c) := by
  obtain ⟨hp,ha,ht⟩ := thin_data
  let K := fun i => lowPart univ (potential c) (thinLevel i)
  have he : filled c = ⋂ i, K i := by
    ext z
    rw [mem_iInter]
    constructor
    · intro hz i
      exact ⟨mem_univ _, (potential_zero.mpr hz).le.trans (hp i).le⟩
    · intro hz
      by_contra hn
      exact (outside_positive h (outside_iff.mpr hn)).not_ge
        (ge_of_tendsto' ht fun i => (hz i).2)
  rw [he]
  apply decreasing_continua
  · exact fun _ _ hij _ hz => ⟨hz.1, le_trans hz.2 (ha hij)⟩
  · intro i
    exact (compact_low h isClosed_univ).of_isClosed_subset
      (isClosed_univ.inter (isClosed_le (continuous_potential c) continuous_const))
      (fun _ hz => ⟨hz.1, le_trans hz.2 (thin_le_one ha i)⟩)
  · exact fun i => connected_low isPreconnected_univ (continuous_potential c)
      (connected_equipotential h (hp i))

/-- The closed sector cuts out a continuum, even when the small filled set is
disconnected. Collapse the other side of the ray pair to its landing point. -/
theorem connected_sector_base (h : CharacteristicGap c g x a b m) :
    IsConnected (sectorBase c x g a b) := by
  have ho := (base_sector h).2
  have hf : filled c ∩ frontier (characteristicSector g x a b) = {x} := by
    rw [ho.frontier_eq]
    ext z
    constructor
    · rintro ⟨hz, hcl, hn⟩
      exact (filled_sector_closure h.landing hz hcl).resolve_right hn
    · rintro rfl
      exact ⟨(base_point h).2, (base_point h).1, sector_excludes_tip h.landing⟩
  rw [sectorBase, inter_comm, closed_side_formula ho hf, ← collapse_image hf]
  exact (connected_filled h.landing.left.chart).image _ (collapse_continuous hf)

open LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn LeanLibrary.ReturnConnectivity
open LeanLibrary.ConformalPullback LeanLibrary.SheetNeighborhood LeanLibrary.SheetTarget
open LeanLibrary.StrictCollar LeanLibrary.FilledCollar LeanLibrary.BufferedReturn
open LeanLibrary.PolynomialLikeReturn LeanLibrary.ReturnFilledSet LeanLibrary.CriticalPhase
open LeanLibrary.CriticalRenormalization LeanLibrary.QuadraticDegree

/-- A bounded degree-two restriction in the critical-value phase. Its critical
value is always in the *target*. It need not stay in the source. -/
structure Thickening (c : ℂ) (m : ℕ) (U D V : Set ℂ) : Prop where
  buffer : BufferedMap c (m+1) D V
  factor : ConformalOn ((quadraticMap c)^[m]) D ((quadraticMap c) ⁻¹' V)
  exactSet : staysIn ((quadraticMap c)^[m+1]) D = trapped c (m+1) U

/-- Thickening at a repelling tip, without assuming the critical orbit stays
in the four-ray piece. The target contains the entire filled sector.
Choose its component at the fixed tip x, which is always in the small set.
Connectedness of the sector base puts c in this same target component. -/
theorem thicken (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) :
    ∃ D V, Thickening c m U D V ∧ sectorBase c x g a b ⊆ V := by
  obtain ⟨N,k⟩ := sheet_neighborhood h hr
  obtain ⟨L,hl,hb,hi,hs⟩ := strict_collar h k
  obtain ⟨V,hv,_,hB,hw,he⟩ :=
    select_component hl (connected_sector_base h.gap) (base_point h.gap) hb
  have hc : c ∈ sectorBase c x g a b := by
    refine ⟨subset_closure (gap_critical h.gap), ?_⟩
    simpa [quadraticMap] using (filled_iter_iff c 0 1).mpr (critical_filled h.gap.landing.parameter)
  have ht := trapped_in_sheet h k
  have he' := hw.trans (interior_subset.trans hi)
  have hg := degree_on_target k hv.opened hv.connected (hB hc) he'
  have hd := trap_before_return (N := N) (V := V) (U := U) (n := m+1) (c := c)
    (fun _ hz => (ht hz).1) (fun _ hz => hB (ht hz).2)
  have hx := (LeanLibrary.PhaseCoincidence.trapped_cycle h).vertex
  have hf := strict_component (collar_strict_hull k hl hi hs) he hw (hd hx) hg.connected
  exact ⟨_, V, ⟨bounded_degree hg hv hf,
    factor_on_target (restrict_chart k) hv.opened he', exact_on_sheet h k hd inter_subset_left⟩, hB⟩

open LeanLibrary.CanonicalRays LeanLibrary.FourRayReturn LeanLibrary.ProperComponent
open LeanLibrary.RationalLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.ReturnLocus LeanLibrary.TowerCriticalVisits LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteWakeMark LeanLibrary.ClosedPullback

variable {D V : Set ℂ}

/-- The two pairs of dynamic rays and their bounded thickening use the same
piece U. No orbit test or connectedness hypothesis occurs in this structure. -/
structure Geometry (c : ℂ) (a b : ℝ) (m : ℕ) (x y : ℂ) (U D V : Set ℂ) : Prop where
  piece : ClosedReturn c (seriesAt c) x a b m U y
  repels : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖
  thick : Thickening c m U D V
  covers : sectorBase c x (seriesAt c) a b ⊆ V

theorem Geometry.marked (G : Geometry c a b m x y U D V) : MarkedReturn c a b m x y U :=
  ⟨G.piece.gap, G.repels, G.piece.result⟩

/-- Milnor §8 for any Mandelbrot parameter in the open wake. -/
theorem milnor_geometry (h : WakeData a b m r) (hc : c ∈ mandelbrotSet)
    (hw : c ∈ openWake a b r) :
    ∃ y U D V, Geometry c a b m (wakeMark a c) y U D V := by
  obtain ⟨_, _, k⟩ := return_at_mark h hc hw
  obtain ⟨U, y, hu⟩ := closed_return_exists k.gap
  obtain ⟨D, V, hd, hv⟩ := thicken hu k.repels
  exact ⟨y, U, D, V, hu, k.repels, hd, hv⟩

/-- The ray labels determine the two vertices and the entire unbounded
piece. There is deliberately no uniqueness claim for the bounded domains. -/
theorem Geometry.unique_piece (G : Geometry c a b m x y U D V)
    {x' y' : ℂ} {U' : Set ℂ} (k : MarkedReturn c a b m x' y' U') :
    x = x' ∧ y = y' ∧ U = U' :=
  ⟨landing_unique G.piece.gap.landing.left.landing k.gap.landing.left.landing,
   landing_unique G.piece.result.left.landing k.piece.left.landing,
   single_return_piece G.marked k⟩

/-- The four rays, the full preimage component and its two finite contacts. -/
theorem Geometry.four_rays (G : Geometry c a b m x y U D V) :
    FourRayReturn c (seriesAt c) x a b m U y ∧
    (∀ z ∈ U, connectedComponentIn
      (((quadraticMap c)^[m+1]) ⁻¹' characteristicSector (seriesAt c) x a b) z = U) ∧
    frontier U ∩ filled c = {x,y} ∧ frontier U ∩ trapped c (m+1) U = {x,y} :=
  ⟨G.piece.result, fun _ hz => return_component G.piece.result.degree hz,
    filled_tips G.piece.gap G.piece.result, trapped_boundary G.piece.gap G.piece.result⟩

/-- Restricting to the bounded domains loses no bounded orbit of the piece
and introduces no extra bounded orbit. -/
theorem Geometry.restriction (G : Geometry c a b m x y U D V) :
    QuadraticLike ((quadraticMap c)^[m+1]) D V ∧
    DegreeTwoOn ((quadraticMap c)^[m+1]) D V c ∧
    staysIn ((quadraticMap c)^[m+1]) D = trapped c (m+1) U :=
  ⟨buffered_quadratic_like G.thick.buffer, G.thick.buffer.degree, G.thick.exactSet⟩

/-- The boundedness test uses only the return orbit, even on the two
boundary rays' landing points. -/
theorem Geometry.orbit_description (G : Geometry c a b m x y U D V) (z : ℂ) :
    let F := (quadraticMap c)^[m+1]
    z ∈ staysIn F D ↔ Bornology.IsBounded (range fun j : ℕ => F^[j] z) ∧
      ∀ j : ℕ, F^[j] z ∈ closure U := by
  dsimp only
  constructor
  · intro hz
    refine ⟨G.thick.buffer.source.bounded.subset (range_subset_iff.mpr hz), ?_⟩
    rw [G.thick.exactSet] at hz
    exact hz.2
  · rintro ⟨hb, ht⟩
    rw [G.thick.exactSet]
    exact ⟨stays_filled G.piece.gap.landing.left.chart (Nat.succ_pos m) hb
      (fun j => mem_range_self j), ht⟩

open LeanLibrary.ClosedRay LeanLibrary.AngularWindows

/-- Four-ray statement for a finite block, in the critical-value phase.
The return uses the ray period, regardless of the period of the old vertex.
Regularity of the second vertex follows on the unbounded piece, before
any use of straightening or comparison of parameters. -/
theorem Geometry.finite_block (G : Geometry c a b m x y U D V) :
    let F := (quadraticMap c)^[m+1]
    let Ω := characteristicSector (seriesAt c) x a b
    let w := (b-a)/(2:ℝ)^(m+1)
    let K := staysIn F D
    RayEnd c (seriesAt c) (direction (a+w)) y ∧
    RayEnd c (seriesAt c) (direction (b-w)) y ∧
    y ≠ x ∧ F y = x ∧ deriv F y ≠ 0 ∧
    DegreeTwoOn F U Ω c ∧ (∀ z ∈ U, connectedComponentIn (F ⁻¹' Ω) z = U) ∧
    frontier U = fourRayBoundary (seriesAt c) x y a b m ∧
    U ∩ outside c = twoWindows (seriesAt c) a b w ∧
    QuadraticLike F D V ∧ K ⊆ closure U ∧ frontier U ∩ K = {x,y} := by
  have H := G.piece.result
  have hy : y ∈ frontier U ∩ trapped c (m+1) U := by
    rw [G.four_rays.2.2.2]
    exact mem_insert_of_mem _ (mem_singleton y)
  refine ⟨H.left, H.right, H.distinct, H.preimage, H.regular y hy.1, H.degree,
    G.four_rays.2.1, H.boundary, H.windows, G.restriction.1, ?_⟩
  rw [G.thick.exactSet]
  exact ⟨trapped_inside, G.four_rays.2.2.2⟩

/-- Critical membership, the unbounded orbit test and connectedness of the
bounded restriction all characterize the same parameter locus. -/
theorem Geometry.tests (G : Geometry c a b m x y U D V) (h : WakeData a b m r)
    (hw : c ∈ openWake a b r) :
    (c ∈ returnLocus a b m r ↔ c ∈ trapped c (m+1) U) ∧
    (c ∈ returnLocus a b m r ↔ ∀ j : ℕ, ((quadraticMap c)^[m+1])^[j] c ∈ closure U) ∧
    (c ∈ returnLocus a b m r ↔ IsConnected (staysIn ((quadraticMap c)^[m+1]) D)) := by
  have he := orbit_test h hw G.marked
  rw [G.thick.exactSet]
  exact ⟨he, he.trans (return_criterion G.piece.gap.landing.parameter),
    connectivity_locus h hw G.marked⟩

/-- Passing to the critical-point phase uses preimages of the very same
domains. The conformal factor is the first m steps on the critical-value phase. -/
theorem Geometry.critical_phase (G : Geometry c a b m x y U D V)
    (hc : c ∈ trapped c (m+1) U) :
    QuadraticLike ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D) (quadraticMap c ⁻¹' V) ∧
    (0 : ℂ) ∈ staysIn ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D) ∧
    staysIn ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D) =
      phase c (trapped c (m+1) U) m := by
  have hs : c ∈ staysIn ((quadraticMap c)^[m+1]) D := G.thick.exactSet.symm ▸ hc
  refine ⟨LeanLibrary.CriticalPhase.critical_phase G.thick.buffer (hs 0) G.thick.factor, ?_⟩
  rw [stays_preimage, G.thick.exactSet]
  exact ⟨zero_on_phase hc, (lift_trapped G.piece).symm⟩

/-- The parameter description includes the root by convention, but the
repelling construction is used only away from that root. -/
theorem return_locus_iff (h : WakeData a b m r) :
    c ∈ returnLocus a b m r ↔ c = r ∨
      (c ∈ openWake a b r ∧ ∃ y U D V, Geometry c a b m (wakeMark a c) y U D V ∧
        IsConnected (staysIn ((quadraticMap c)^[m+1]) D)) := by
  constructor
  · intro ht
    have hc := (return_locus_compact h).2.1 ht
    rw [wake_formula h] at hc
    rcases hc with he | ⟨hm,hw⟩
    · exact Or.inl he
    obtain ⟨y,U,D,V,G⟩ := milnor_geometry h hm hw
    exact Or.inr ⟨hw,y,U,D,V,G,(G.tests h hw).2.2.mp ht⟩
  · rintro (rfl | ⟨hw, y, U, D, V, G, hk⟩)
    · exact (return_locus_compact h).2.2
    exact (G.tests h hw).2.2.mpr hk

open LeanLibrary.FullTrappedSet

/-- All conclusions refer to the bounded restriction just constructed. -/
theorem Geometry.filled_set (G : Geometry c a b m x y U D V) :
    let K := staysIn ((quadraticMap c)^[m+1]) D
    IsCompact K ∧ IsConnected Kᶜ ∧ PhaseCycle c K (m+1) x ∧
    frontier U ∩ K = {x,y} ∧ (IsConnected K ↔ c ∈ K) := by
  dsimp only
  rw [G.thick.exactSet]
  exact ⟨trapped_compact _ _ _, trapped_full G.piece, trapped_cycle G.piece,
    G.four_rays.2.2.2, connected_iff_critical G.piece⟩

/-- The conformal factor identifies the two filled sets and intertwines the
returns. Even without capture this describes the set of points staying in
the preimage, without asserting that the preimage domain is connected. -/
theorem Geometry.transfer (G : Geometry c a b m x y U D V) :
    let f := quadraticMap c
    let F := f^[m+1]
    ConformalOn (f^[m]) D (f ⁻¹' V) ∧
    BijOn (f^[m]) (staysIn F D) (staysIn F (f ⁻¹' D)) ∧ Function.Commute (f^[m]) F := by
  dsimp only
  refine ⟨G.thick.factor, ?_, ?_⟩
  · rw [stays_preimage, G.thick.exactSet, ← lift_trapped G.piece]
    exact ((trapped_cycle G.piece).simple m (Nat.lt_succ_self m)).bijOn_image
  · intro z
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]

/-- A non-root member gives both connected quadratic-like restrictions at
once, with the original ray labels, domains related by pullback, and the
critical point in the second filled set. -/
theorem milnor_connected_return (h : WakeData a b m r) (ht : c ∈ returnLocus a b m r)
    (hne : c ≠ r) :
    ∃ y U D V, Geometry c a b m (wakeMark a c) y U D V ∧
      let f := quadraticMap c
      let F := f^[m+1]
      QuadraticLike F D V ∧ IsConnected (staysIn F D) ∧
      QuadraticLike F (f ⁻¹' D) (f ⁻¹' V) ∧ IsConnected (staysIn F (f ⁻¹' D)) ∧
      (0 : ℂ) ∈ staysIn F (f ⁻¹' D) ∧ staysIn F (f ⁻¹' D) = (f^[m]) '' staysIn F D := by
  have hc := (return_locus_compact h).2.1 ht
  rw [wake_formula h] at hc
  obtain ⟨hm, hw⟩ := hc.resolve_left hne
  obtain ⟨y, U, D, V, G⟩ := milnor_geometry h hm hw
  obtain ⟨hq, hz, _⟩ := G.critical_phase ((G.tests h hw).1.mp ht)
  have hk := (G.tests h hw).2.2.mp ht
  have he := G.transfer.2.1.image_eq.symm
  refine ⟨y, U, D, V, G, G.restriction.1, hk, hq, ?_, hz, he⟩
  rw [he]
  exact LeanLibrary.SimplePhases.phase_connected hk m

/-- The parameter test implies renormalizability with no supplied ray
piece, no choice of domains and no separate repelling hypothesis. -/
theorem renormalizable_of_mem (h : WakeData a b m r) (ht : c ∈ returnLocus a b m r)
    (hne : c ≠ r) : Renormalizable (m+1) c := by
  obtain ⟨_, _, _, _, _, _, _, hq, _, hz, _⟩ := milnor_connected_return h ht hne
  exact ⟨_, _, hq, hz⟩

/-- The old period controls contacts, whereas the ray period controls the
return. This also covers a primitive portrait and a disconnected small set. -/
theorem Geometry.phase_contact (G : Geometry c a b m x y U D V)
    {p i j : ℕ} (hp : minimalPeriod (quadraticMap c) x = p)
    (hi : i < m+1) (hj : j < m+1) (hne : i ≠ j) :
    let K := staysIn ((quadraticMap c)^[m+1]) D
    phase c K i ∩ phase c K j =
      if i % p = j % p then {(quadraticMap c)^[i] x} else ∅ := by
  have H := G.filled_set.2.2.1
  have hper : IsPeriodicPt (quadraticMap c) (m+1) x := H.fixed
  have hpos := hper.minimalPeriod_pos (Nat.succ_pos m)
  have he : (quadraticMap c)^[i] x = (quadraticMap c)^[j] x ↔ i % p = j % p := by
    rw [← hp, ← iterate_mod_minimalPeriod_eq (n := i), ← iterate_mod_minimalPeriod_eq (n := j)]
    exact iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt i hpos) (Nat.mod_lt j hpos)
  dsimp only
  split
  · next hij =>
    ext z
    constructor
    · exact fun hz => mem_singleton_iff.mpr (phase_coincidence H hi hj hne hz.1 hz.2).1
    · rintro rfl
      exact ⟨⟨x, H.vertex, rfl⟩, ⟨x, H.vertex, (he.mpr hij).symm⟩⟩
  · next hij =>
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hl,hr⟩ := phase_coincidence H hi hj hne hz.1 hz.2
    exact hij (he.mp (hl.symm.trans hr))

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.RationalSatelliteChains

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

/-- At a specified level the vertex is the original analytic mark. No change
of marking, and no hypothesis that the vertex has the ray period, is needed. -/
theorem level_geometry (S : ∀ i, LevelSector p H θ roots i) (i : ℕ)
    (hc : c ∈ mandelbrotSet ∩ sectorOpen S i) :
    minimalPeriod (quadraticMap c) ((S i).f c) = p i ∧
    ∃ y U D V, Geometry c (S i).a (S i).b (S i).m ((S i).f c) y U D V ∧
      QuadraticLike ((quadraticMap c)^[p (i+1)]) D V ∧
      (c ∈ levelLocus S i ↔ IsConnected (staysIn ((quadraticMap c)^[p (i+1)]) D)) := by
  obtain ⟨y,U,D,V,G⟩ := milnor_geometry (S i).data.wake hc.1 hc.2
  have hl := (S i).data.branch.label hc.2
  rw [← hl] at G
  refine ⟨(S i).data.branch.exactPeriod c (Or.inr hc.2), y, U, D, V, G, ?_⟩
  rw [(S i).length]
  exact ⟨G.restriction.1, (G.tests (S i).data.wake hc.2).2.2⟩

/-- Every level of an address passing all critical orbit tests admits a
quadratic-like restriction in the critical-point phase. -/
theorem tower_renormalizable (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (ht : ∀ i, c ∈ levelLocus S i) (i : ℕ) :
    Renormalizable (p (i+1)) c := by
  rw [(S i).length]
  refine renormalizable_of_mem (S i).data.wake (ht i) ?_
  have hw := (limit_inside h S i (all_in_wakes S ht)).2
  exact ne_of_mem_of_not_mem hw (root_not_open (S i).data.wake)

/-! ## Portraits in the parameter plane -/

/-- The dynamical description of the small locus at the end of Lemma 8.1,
with its root adjoined. This definition uses a single four-ray piece for
every iterate of the critical value. It makes no reference to a tuning map. -/
def portraitLocus (a b : ℝ) (m : ℕ) (r : ℂ) : Set ℂ :=
  insert r {d ∈ mandelbrotSet ∩ openWake a b r |
    ∃ x y U, CharacteristicGap d (seriesAt d) x a b m ∧
      FourRayReturn d (seriesAt d) x a b m U y ∧
      ∀ j : ℕ, ((quadraticMap d)^[m+1])^[j] d ∈ closure U}

/-- The single-piece orbit condition agrees with the intersection of
the finite parameter tests. The marked piece is forced by its ray data. -/
theorem portrait_locus_eq (h : WakeData a b m r) :
    portraitLocus a b m r = returnLocus a b m r := by
  ext d
  constructor
  · rintro (rfl | ⟨⟨hd, hw⟩, x, y, U, gap, k, hk⟩)
    · exact (return_locus_compact h).2.2
    obtain ⟨z, W, D, V, G⟩ := milnor_geometry h hd hw
    have hx : x = wakeMark a d :=
      landing_unique gap.landing.left.landing G.piece.gap.landing.left.landing
    subst x
    have hu := (G.unique_piece ⟨G.piece.gap, G.repels, k⟩).2.2
    apply (G.tests h hw).2.1.mpr
    rw [hu]
    exact hk
  · intro ht
    have hd := (return_locus_compact h).2.1 ht
    rw [wake_formula h] at hd
    rcases hd with he | ⟨hm,hw⟩
    · exact Or.inl he
    obtain ⟨y, U, D, V, G⟩ := milnor_geometry h hm hw
    exact Or.inr ⟨⟨hm,hw⟩, _, y, U, G.piece.gap, G.piece.result, (G.tests h hw).2.1.mp ht⟩

/-- Rational satellite addresses give genuine marked examples at every
level. Even on the wake limit, connectedness is subject to the orbit test. -/
theorem rational_tower_geometry (hq : ∀ i, 1 < (θ i).den) :
    ∃ (H : ℕ → Set ℂ) (r : ℕ → ℂ) (S : ∀ i, LevelSector (chainPeriod θ) H θ r i),
      FromMain θ (H,r) ∧ IsCompact (wakeLimit S) ∧ IsConnected (wakeLimit S) ∧
      ∀ c ∈ wakeLimit S, ∀ i,
        minimalPeriod (quadraticMap c) ((S i).f c) = chainPeriod θ i ∧
        ∃ y U D V, Geometry c (S i).a (S i).b (S i).m ((S i).f c) y U D V ∧
          QuadraticLike ((quadraticMap c)^[chainPeriod θ (i+1)]) D V ∧
          (c ∈ levelLocus S i ↔ IsConnected (staysIn ((quadraticMap c)^[chainPeriod θ (i+1)]) D)) := by
  obtain ⟨H, r, S, h, hk, hs, _⟩ := marked_chain_from_main hq
  exact ⟨H, r, S, h, hk, hs, fun _ hc i => level_geometry S i (limit_inside h.2 S i hc)⟩

open Metric LeanLibrary.FiniteCutCore LeanLibrary.CompactSides
open LeanLibrary.LocalSatelliteCriterion

/-- It suffices to pass the critical orbit test at arbitrarily deep levels
where the component is small. Neither membership at the other levels nor
nesting of the portrait loci is assumed. -/
theorem local_of_small_portraits (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop,
      let L := portraitLocus (S i).a (S i).b (S i).m (roots i)
      c ∈ L ∧ diam (connectedComponentIn L c) < ε) :
    ConnectedAtPoint mandelbrotSet c := by
  have ht : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop,
      c ∈ levelLocus S i ∧ diam (levelComponent S c i) < ε := by
    intro ε he
    apply (hs ε he).mono
    intro i hi
    dsimp only at hi
    rw [portrait_locus_eq (S i).data.wake] at hi
    exact hi
  have hc : c ∈ wakeLimit S := by
    apply mem_iInter.mpr
    intro i
    obtain ⟨j, ⟨hj, _⟩, hij⟩ := ((ht 1 one_pos).and_eventually (eventually_gt_atTop i)).exists
    obtain ⟨hm,hw⟩ := deeper_body h S hij ((return_locus_compact (S j).data.wake).2.1 hj)
    exact ⟨hm, subset_closure hw⟩
  apply core_connected_at isCompact_mandelbrotSet mandelbrot_connected.isPreconnected
    (limit_inside h S 0 hc).1
  intro z hz
  apply mem_singleton_iff.mpr
  by_contra hn
  obtain ⟨i, ⟨hi, hd⟩, ha⟩ :=
    ((ht (dist z c) (dist_pos.mpr hn)).and_eventually (eventual_avoidance h S hc)).exists
  obtain ⟨hm,hw⟩ := limit_inside h S i hc
  have hz' := level_core S i hw hi (return_at_mark (S i).data.wake hm hw)
    (label_at_limit h S hc i).1 ha hz
  exact hd.not_ge (dist_le_diam_of_mem (component_bounded S c i) hz' (mem_connectedComponentIn hi))

end LeanLibrary.MilnorGeometry

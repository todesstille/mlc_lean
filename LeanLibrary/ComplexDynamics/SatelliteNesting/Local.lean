module

public import LeanLibrary.ComplexDynamics.SatelliteNesting.Central

/-!
# Local connectivity from small orbit loci
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.ClosedReturnMap LeanLibrary.DecreasingContinua
open LeanLibrary.HyperbolicComponents LeanLibrary.InfiniteSatelliteMarks LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.OrbitCut LeanLibrary.ParabolicRoots
open LeanLibrary.PhaseCoincidence LeanLibrary.ReturnLocus LeanLibrary.SatelliteTower
open LeanLibrary.SimplePhases LeanLibrary.TowerCriticalVisits LeanLibrary.TrappedReturn

variable {c x y r : ℂ} {m : ℕ} {a b : ℝ} {U : Set ℂ}
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

/-! ## Shrinking portraits and local connectivity

We use the orbit definition preceding Theorem 8.2 of Milnor. No tuning
homeomorphism is assumed. The finite cuts used here give a direct
alternative to the parameter fiber argument of Schleicher.
-/

open LeanLibrary.SectorComponents LeanLibrary.FiniteCutCore LeanLibrary.CompactSides
open LeanLibrary.MandelbrotConnected LeanLibrary.LocalSatelliteCriterion

/-- In a connected marked return, the first n points of the critical
value orbit are distinct. A collision would put c at the vertex. -/
theorem orbit_distinct (k : ClosedReturn c (seriesAt c) x a b m U y)
    (hc : c ∈ trapped c (m+1) U) :
    InjOn (fun i : ℕ => (quadraticMap c)^[i] c) (Iio (m+1)) := by
  intro i hi j hj he
  by_contra hn
  have H := trapped_cycle k
  have hz := phase_coincidence H hi hj hn (mem_image_of_mem _ hc) ⟨c,hc,he.symm⟩
  have hv := H.simple i hi hc H.vertex hz.1
  subst x
  exact sector_excludes_tip k.gap.landing (gap_critical k.gap)

/-- An unbounded collection of marked returns through c rules out every
preperiodic critical orbit, even with no compatibility between portraits. -/
def DeepReturns (c : ℂ) : Prop :=
  ∀ N : ℕ, ∃ a b m r, WakeData a b m r ∧ N ≤ m ∧ c ∈ returnLocus a b m r

theorem deep_nonroot (h : DeepReturns c) (N : ℕ) :
    ∃ a b m r, WakeData a b m r ∧ N ≤ m ∧ c ∈ returnLocus a b m r ∧ c ≠ r := by
  obtain ⟨a,b,m,r,hw,hn,ht⟩ := h N
  by_cases he : c = r
  · subst r
    obtain ⟨A,B,l,s,H,hl,hs⟩ := h (m+1)
    refine ⟨A,B,l,s,H,by omega,hs,?_⟩
    rintro rfl
    have hu := order_unique (root_portrait hw).1 (root_portrait H).1
    omega
  exact ⟨a,b,m,r,hw,hn,ht,he⟩

theorem critical_injective (h : DeepReturns c) :
    Injective (fun i : ℕ => (quadraticMap c)^[i] c) := by
  intro i j he
  obtain ⟨a,b,m,r,hw,hm,hc,hn⟩ := deep_nonroot h (max i j)
  obtain ⟨ho,_,_,_,_,G,_⟩ := ((return_locus_iff hw).mp hc).resolve_left hn
  exact orbit_distinct G.piece ((G.tests hw ho).1.mp hc)
    (show i < m+1 by omega) (show j < m+1 by omega) he

theorem deep_avoids (h : DeepReturns c) (hf : (quadraticMap c)^[m+1] x = x) :
    ¬ VisitsVertex c x := by
  rintro ⟨n,hn⟩
  have he : (quadraticMap c)^[m+1+n] c = (quadraticMap c)^[n] c := by
    rw [iterate_add_apply,hn,hf]
  have hi := critical_injective h (show (quadraticMap c)^[m+1+n] c = (quadraticMap c)^[n] c from he)
  omega

theorem deep_core (h : DeepReturns c) (hw : WakeData a b m r)
    (hc : c ∈ returnLocus a b m r) (hn : c ≠ r) :
    cutCore mandelbrotSet c ⊆ connectedComponentIn (returnLocus a b m r) c := by
  obtain ⟨ho,_,_,_,_,G,_⟩ := ((return_locus_iff hw).mp hc).resolve_left hn
  exact core_trapped hw ho G.marked hc (deep_avoids h (trapped_cycle G.piece).fixed)

/-- The hypotheses cover both the entire orbit locus and just its
component through the root. The sets may be chosen separately for each ε. -/
def SmallAt (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b m r, WakeData a b m r ∧ c ∈ returnLocus a b m r ∧
    diam (rootComponent a b m r) < ε ∧ diam (connectedComponentIn (returnLocus a b m r) c) < ε

theorem small_deep (h : SmallAt c) : DeepReturns c := by
  intro N
  obtain ⟨δ,hd,hδ⟩ := component_size N
  obtain ⟨a,b,m,r,hw,hc,hm,_⟩ := h δ hd
  exact ⟨a,b,m,r,hw,le_of_not_ge (fun he => hm.not_ge (hδ hw he)),hc⟩

theorem small_nonroot (h : SmallAt c) {ε : ℝ} (he : 0 < ε) :
    ∃ a b m r, WakeData a b m r ∧ c ∈ returnLocus a b m r ∧ c ≠ r ∧
      diam (connectedComponentIn (returnLocus a b m r) c) < ε := by
  obtain ⟨a,b,m,r,hw,hc,_,hm⟩ := h ε he
  by_cases hr : c = r
  · subst r
    obtain ⟨δ,hd,hδ⟩ := component_size m
    obtain ⟨A,B,l,s,H,ht,hs,hl⟩ := h (min ε δ) (lt_min he hd)
    refine ⟨A,B,l,s,H,ht,?_,(lt_min_iff.mp hl).1⟩
    rintro rfl
    have hu := order_unique (root_portrait hw).1 (root_portrait H).1
    exact (lt_min_iff.mp hs).2.not_ge (hδ H (by omega))
  exact ⟨a,b,m,r,hw,hc,hr,hm⟩

theorem small_core (h : SmallAt c) : cutCore mandelbrotSet c = {c} := by
  obtain ⟨a,b,m,r,hw,hc,_⟩ := h 1 one_pos
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (core_self
    ((return_locus_compact hw).2.1 hc).1))
  intro z hz
  apply mem_singleton_iff.mpr
  by_contra hn
  obtain ⟨A,B,l,s,H,ht,hs,hl⟩ := small_nonroot h (dist_pos.mpr hn)
  have hb := (compact_component (return_locus_compact H).1 c).isBounded
  exact hl.not_ge (dist_le_diam_of_mem hb (deep_core (small_deep h) H ht hs hz)
    (mem_connectedComponentIn ht))

theorem local_of_small (h : SmallAt c) : ConnectedAtPoint mandelbrotSet c := by
  obtain ⟨a,b,m,r,hw,hc,_⟩ := h 1 one_pos
  exact core_connected_at isCompact_mandelbrotSet mandelbrot_connected.isPreconnected
    ((return_locus_compact hw).2.1 hc).1 (small_core h).subset

/-- No ordering of the portraits, lower bound on periods, or satellite
assumption is needed in this pointwise implication. -/
theorem local_of_arbitrarily_small_portraits
    (hs : ∀ ε : ℝ, 0 < ε → ∃ a b m r, WakeData a b m r ∧ c ∈ portraitLocus a b m r ∧
      diam (portraitLocus a b m r) < ε) : ConnectedAtPoint mandelbrotSet c := by
  apply local_of_small
  intro ε he
  obtain ⟨a,b,m,r,hw,hc,hd⟩ := hs ε he
  rw [portrait_locus_eq hw] at hc hd
  have hb := (return_locus_compact hw).1.isBounded
  exact ⟨a,b,m,r,hw,hc,(diam_mono (connectedComponentIn_subset _ _) hb).trans_lt hd,
    (diam_mono (connectedComponentIn_subset _ _) hb).trans_lt hd⟩

/-- The shrinking implication in the orbit formulation of a small copy.
This also covers a preliminary portrait, without assuming local connectivity
is invariant under an embedding of the parameter plane. -/
theorem local_of_shrinking_copies {X : ℕ → Set ℂ}
    (hw : ∀ i, ∃ a b m r, WakeData a b m r ∧ X i = portraitLocus a b m r)
    (hn : Antitone X) (hd : Tendsto (fun i => diam (X i)) atTop (𝓝 0)) :
    ∃ c, (⋂ i, X i) = {c} ∧ ConnectedAtPoint mandelbrotSet c := by
  have hK : ∀ i, IsCompact (X i) ∧ (X i).Nonempty := by
    intro i
    obtain ⟨a,b,m,r,h,he⟩ := hw i
    rw [he,portrait_locus_eq h]
    exact ⟨(return_locus_compact h).1,r,(return_locus_compact h).2.2⟩
  obtain ⟨c,hc⟩ := nested_nonempty hn (fun i => (hK i).1) (fun i => (hK i).2)
  have ht := mem_iInter.mp hc
  refine ⟨c,Subset.antisymm ?_ (singleton_subset_iff.mpr hc),local_of_arbitrarily_small_portraits ?_⟩
  · intro z hz
    exact mem_singleton_iff.mpr (zero_on_tail ht (fun i => (hK i).1.isBounded)
      (Eventually.of_forall (mem_iInter.mp hz)) (fun _ he => (hd.eventually (gt_mem_nhds he)).frequently))
  · intro ε he
    obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds he)).exists
    obtain ⟨a,b,m,r,h,heq⟩ := hw i
    exact ⟨a,b,m,r,h,heq ▸ ht i,heq ▸ hi⟩

open LeanLibrary.RationalSatelliteChains

theorem deep_of_levels (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) (ht : ∀ i, c ∈ levelLocus S i) :
    DeepReturns c := by
  intro N
  have hp := (all_strict h (all_positive h)).id_le (N+1)
  rw [(S N).length] at hp
  exact ⟨_,_,_,_,(S N).data.wake,Nat.le_of_succ_le_succ hp,ht N⟩

/-- No orbit tests are assumed as input. Each rational satellite address
admits a continuum of parameters, possibly a point, passing every test. -/
theorem rational_tower (hq : ∀ i, 1 < (θ i).den) :
    ∃ (H : ℕ → Set ℂ) (r : ℕ → ℂ) (S : ∀ i, LevelSector (chainPeriod θ) H θ r i),
      FromMain θ (H,r) ∧ Antitone (levelLocus S) ∧ Antitone (central S) ∧
        IsCompact (⋂ i, central S i) ∧ IsConnected (⋂ i, central S i) ∧
        ∀ c ∈ ⋂ i, central S i, c ∈ wakeLimit S ∧
          Injective (fun i : ℕ => (quadraticMap c)^[i] c) ∧
          ∀ i, c ∈ levelLocus S i ∧ SimplyRenormalizable (chainPeriod θ (i+1)) c := by
  obtain ⟨H,r,S,h,_⟩ := marked_chain_from_main hq
  obtain ⟨hk,hc,ht⟩ := central_limit h.2 S
  refine ⟨H,r,S,h,level_nesting h.2 S,central_nesting h.2 S,hk,hc,?_⟩
  intro c he
  have hh : ∀ i, c ∈ levelLocus S i :=
    fun i => connectedComponentIn_subset _ _ (mem_iInter.mp he i)
  exact ⟨(ht c he).1,critical_injective (deep_of_levels h.2 S hh),
    fun i => ⟨hh i,(ht c he).2 i⟩⟩

/-- Shrinkage of just the components containing the roots suffices. -/
theorem local_of_small_central (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ i, diam (central S i) < ε) :
    ∃ c, (⋂ i, central S i) = {c} ∧ ConnectedAtPoint mandelbrotSet c := by
  obtain ⟨c,hc⟩ := (central_limit h S).2.1.nonempty
  have ht := mem_iInter.mp hc
  refine ⟨c,Subset.antisymm ?_ (singleton_subset_iff.mpr hc),local_of_small ?_⟩
  · intro z hz
    apply mem_singleton_iff.mpr
    by_contra hn
    obtain ⟨i,hi⟩ := hd _ (dist_pos.mpr hn)
    exact hi.not_ge (dist_le_diam_of_mem (central_compact S i).isBounded (mem_iInter.mp hz i) (ht i))
  · intro ε he
    obtain ⟨i,hi⟩ := hd ε he
    have hh : c ∈ connectedComponentIn (levelLocus S i) (roots i) := ht i
    refine ⟨_,_,_,_,(S i).data.wake,connectedComponentIn_subset _ _ hh,hi,?_⟩
    change diam (connectedComponentIn (levelLocus S i) c) < ε
    rw [← connectedComponentIn_eq hh]
    exact hi

end LeanLibrary.SatelliteNesting

module

public import LeanLibrary.ComplexDynamics.Tuning.FiniteFibers

/-! Straightening detects shrinking of arbitrary connected sets, with a
uniform modulus for each fixed marked wake. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.TowerCriticalVisits LeanLibrary.RationalAttachments
open LeanLibrary.CanonicalRays LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}


/-- The inverse direction of shrinking uses connectedness of the
source sets. No continuous choice of inverse is needed. -/
theorem inverse_modulus (hw : WakeData α β m w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (E : Set ℂ) (F : ℂ → ℂ), IsPreconnected E →
      (∀ z ∈ E, StraightensTo α β m w z (F z)) →
      diam (F '' E) < δ → diam E < ε := by
  by_contra hn
  push Not at hn
  have hex (n : ℕ) : ∃ (E : Set ℂ) (F : ℂ → ℂ) (x y : ℂ), IsPreconnected E ∧
      (∀ z ∈ E, StraightensTo α β m w z (F z)) ∧ diam (F '' E) < 1 / (n+1:ℝ) ∧
      x ∈ E ∧ y ∈ E ∧ ε/2 < dist x y := by
    obtain ⟨E,F,hE,hF,hb,h⟩ := hn (1 / (n+1:ℝ)) (by positivity)
    have h' : ∃ x ∈ E, ∃ y ∈ E, ε/2 < dist x y := by
      by_contra ha
      push Not at ha
      exact (not_le.mpr (half_lt_self hε)) (h.trans (diam_le_of_forall_dist_le (by positivity) ha))
    obtain ⟨x,hx,y,hy,hd⟩ := h'
    exact ⟨E,F,x,y,hE,hF,hb,hx,hy,hd⟩
  choose E F X Y T HG HB HX HY HL using hex
  obtain ⟨⟨a,b⟩,_,s,hs,ht⟩ := (full_graph_compact hw).tendsto_subseq
    (x:=fun i => (X i,F i (X i))) (fun i => HG i _ (HX i))
  have ha : Tendsto (fun n => X (s n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp ht
  have hb : Tendsto (fun n => F (s n) (X (s n))) atTop (𝓝 b) := (continuous_snd.tendsto _).comp ht
  obtain ⟨r,⟨hr,hr'⟩,havoid⟩ := (Ioo_infinite (show (0:ℝ) < ε/4 by positivity)).exists_notMem_finite
    ((finite_straightening_fiber hw b).image (fun z => dist z a))
  have hi : fiber α β m w b ⊆ (sphere a r)ᶜ := fun z hz hh =>
    havoid ⟨z,hz,mem_sphere.mp hh⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp
    (fiber_control hw isClosed_sphere.isOpen_compl hi)
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hs.tendsto_atTop
  obtain ⟨j,hx,hb',hs'⟩ := ((Metric.tendsto_nhds.mp ha r hr).and
    ((Metric.tendsto_nhds.mp hb (δ/2) (by positivity)).and
      (he.eventually (gt_mem_nhds (half_pos hδ))))).exists
  let i := s j
  have hy : r ≤ dist (Y i) a := by
    have hu := (HL i).trans_le (dist_triangle_right (X i) (Y i) a)
    change dist (X i) a < r at hx
    linarith
  obtain ⟨z,hz,hza⟩ := (T i).intermediate_value (HX i) (HY i)
    (show ContinuousOn (fun z => dist z a) _ from (continuous_id.dist continuous_const).continuousOn)
    (show r ∈ Icc _ _ from ⟨hx.le,hy⟩)
  have hB : IsBounded (F i '' E i) := isCompact_mandelbrotSet.isBounded.subset
    (image_subset_iff.mpr fun z hz => (HG i z hz).target hw)
  have hz' : dist (F i z) (F i (X i)) < δ/2 :=
    (dist_le_diam_of_mem hB (mem_image_of_mem _ hz) (mem_image_of_mem _ (HX i))).trans_lt
      ((HB i).trans hs')
  have hh : dist (F i z) b < δ :=
    (dist_triangle _ (F i (X i)) _).trans_lt ((add_lt_add hz' hb').trans_eq (add_halves δ))
  exact hu hh (HG i z hz) (mem_sphere.mpr hza)

theorem connected_singleton_iff (hw : WakeData α β m w) (hc : IsPreconnected K)
    (hf : ∀ z ∈ K, StraightensTo α β m w z (f z)) :
    K.Subsingleton ↔ (f '' K).Subsingleton := by
  refine ⟨fun h => h.image _,fun h x hx y hy => ?_⟩
  have hh : IsBounded K :=
    (return_locus_compact hw).1.isBounded.subset fun z hz => (hf z hz).source hw
  by_contra hn
  obtain ⟨δ,hδ,hi⟩ := inverse_modulus hw (dist_pos.mpr hn)
  have he := h.eq_singleton_of_mem (mem_image_of_mem f hx)
  exact (hi K f hc hf (by rwa [he,diam_singleton])).not_ge (dist_le_diam_of_mem hh hx hy)

theorem forward_modulus (hw : WakeData α β m w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (E : Set ℂ) (F : ℂ → ℂ),
      (∀ z ∈ E, StraightensTo α β m w z (F z)) →
      diam E < δ → diam (F '' E) < ε := by
  have : CompactSpace (returnLocus α β m w) :=
    isCompact_iff_compactSpace.mp (return_locus_compact hw).1
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_straightening hw)) _ (half_pos hε)
  refine ⟨δ,hδ,fun E F he hd => lt_of_le_of_lt (diam_le_of_forall_dist_le
    (half_pos hε).le ?_) (half_lt_self hε)⟩
  have hb : IsBounded E := (return_locus_compact hw).1.isBounded.subset
    fun z hz => (he z hz).source hw
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  let a : returnLocus α β m w := ⟨x,(he x hx).source hw⟩
  let b : returnLocus α β m w := ⟨y,(he y hy).source hw⟩
  rw [← (parameter_iff hw a).mpr (he x hx),← (parameter_iff hw b).mpr (he y hy)]
  exact (hu (a:=a) (b:=b) ((dist_le_diam_of_mem hb hx hy).trans_lt hd)).le

/-- A fixed straightening preserves and reflects diameter convergence
for connected sets, even if they are not nested or closed. -/
theorem shrinking_iff {ι : Type*} {l : Filter ι} {E : ι → Set ℂ} {F : ι → ℂ → ℂ}
    (hw : WakeData α β m w) (hc : ∀ i, IsPreconnected (E i))
    (hf : ∀ i z, z ∈ E i → StraightensTo α β m w z (F i z)) :
    Tendsto (fun i => diam (E i)) l (𝓝 0) ↔
      Tendsto (fun i => diam (F i '' E i)) l (𝓝 0) := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero,abs_of_nonneg diam_nonneg]
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hi⟩ := forward_modulus hw hε
    exact (h δ hδ).mono fun i => hi (E i) (F i) (hf i)
  intro h ε hε
  obtain ⟨δ,hδ,hi⟩ := inverse_modulus hw hε
  exact (h δ hδ).mono fun i => hi (E i) (F i) (hc i) (hf i)

theorem chain_connected (h : SatelliteChain p B θ roots) (j : ℕ) :
    IsPreconnected (chainFrom B j) := by
  have he : chainFrom B j = ⋃ n : ℕ, closure (B (j+n)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
      exact mem_iUnion.mpr ⟨l,hz⟩
    intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact mem_iUnion₂.mpr ⟨j+n,Nat.le_add_right _ _,hn⟩
  rw [he]
  refine IsPreconnected.iUnion_of_chain (fun n => ?_) (fun n => ⟨roots (j+n),(h.attaches (j+n)).2.1⟩)
  have hi (k : ℕ) : IsHypComponent (p k) (B k) := by
    cases k with
    | zero => exact h.initial
    | succ k => rw [h.periods]; exact (h.attaches k).1
  obtain ⟨_,_,hh⟩ := hi (j+n)
  rw [hh]
  exact isPreconnected_connectedComponentIn.closure

theorem address_connected (h : SatelliteChain p B θ roots) :
    IsConnected (addressLimit B) := by
  obtain ⟨S⟩ := tower_exists h
  have he : addressLimit B = ⋂ n, closure (chainFrom B (n+1)) :=
    Subset.antisymm (subset_iInter fun n => iInter_subset _ _) (subset_iInter fun n =>
      (iInter_subset (fun n => closure (chainFrom B (n+1))) n).trans
        (closure_mono (chain_anti B (Nat.le_succ n))))
  rw [he]
  apply isConnected_iInter_of_directed
  · intro i j
    exact ⟨max i j,closure_mono (chain_anti B (Nat.succ_le_succ (le_max_left _ _))),
      closure_mono (chain_anti B (Nat.succ_le_succ (le_max_right _ _)))⟩
  · exact fun i => ⟨roots i,subset_closure (mem_iUnion₂.mpr ⟨i+1,le_rfl,(h.attaches i).2.1.2⟩)⟩
  · exact chain_compact h S
  · exact fun n => (chain_connected h _).closure

/-- Removing an arbitrary fixed finite prefix neither creates nor
destroys convergence of the closed component tails to a point. -/
theorem address_shrinking (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    Tendsto (fun k => diam (closure (chainFrom B k))) atTop (𝓝 0) ↔
      Tendsto (fun k => diam (closure (chainFrom (imageChain S i) k))) atTop (𝓝 0) := by
  have hc (k : ℕ) : closure (chainFrom B (i+k+1)) ⊆ levelLocus S i :=
    (closure_mono (chain_anti B (show i+1 ≤ i+k+1 by omega))).trans (chain_capture h S i)
  have he := shrinking_iff (l:=atTop) (E:=fun k => closure (chainFrom B (i+k+1)))
    (F:=fun _ => levelMap S i) (S i).data.wake
    (fun _ => (chain_connected h _).closure) (fun k _ hz => levelMap_spec (hc k hz))
  rw [← tendsto_add_atTop_iff_nat (i+1)]
  simpa only [closed_tail_image h S,show ∀ k : ℕ, k+(i+1) = i+k+1 by intros; omega] using he

theorem address_singleton_iff (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    (addressLimit B).Subsingleton ↔ (addressLimit (imageChain S i)).Subsingleton := by
  rw [← address_image h S]
  exact connected_singleton_iff (S i).data.wake (address_connected h).isPreconnected
    fun _ hz => levelMap_spec (chain_capture h S i (mem_iInter.mp hz (i+1)))

open LeanLibrary.CompactSides LeanLibrary.FiniteCutCore LeanLibrary.MandelbrotConnected

/-- This uses the central return components, not just the accumulation
set of the closed hyperbolic components. No equality of the two kinds
of limits is needed. -/
theorem central_image_local (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ)
    (hu : (levelMap S i '' (⋂ j, central S j)).Subsingleton) :
    ∃ c, (⋂ j, central S j) = {c} ∧ ConnectedAtPoint mandelbrotSet c := by
  obtain ⟨_,hc,_,ht⟩ := satellite_continuum h S
  have hi : (⋂ j, central S j) ⊆ levelLocus S i :=
    (iInter_subset (central S) i).trans (connectedComponentIn_subset _ _)
  have hs := (connected_singleton_iff (f:=levelMap S i) (S i).data.wake hc.isPreconnected
    (fun _ hz => levelMap_spec (hi hz))).mpr hu
  obtain ⟨c,hc'⟩ := hc.nonempty
  have he := hs.eq_singleton_of_mem hc'
  have hm := (levelMap_spec (hi hc')).source (S i).data.wake
  exact ⟨c,he,core_connected_at isCompact_mandelbrotSet mandelbrot_connected.isPreconnected
    ((return_locus_compact (S i).data.wake).2.1 hm).1 ((ht c hc').1.trans he.subset)⟩

theorem central_image_shrinking (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    Tendsto (fun j => diam (central S j)) atTop (𝓝 0) ↔
      Tendsto (fun j => diam (levelMap S i '' central S j)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat i,← tendsto_add_atTop_iff_nat (f:=fun j =>
    diam (levelMap S i '' central S j)) i]
  exact shrinking_iff (F:=fun _ => levelMap S i) (E:=fun j => central S (j+i)) (S i).data.wake
    (fun j => (central_connected S (j+i)).isPreconnected) fun j z hz =>
      levelMap_spec (connectedComponentIn_subset _ _ (central_nesting h S (Nat.le_add_left i j) hz))

end LeanLibrary.Tuning

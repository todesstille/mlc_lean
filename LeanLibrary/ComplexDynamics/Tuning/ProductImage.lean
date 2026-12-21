module

public import LeanLibrary.ComplexDynamics.Tuning.Surjective

/-! The exact image of an entire subcopy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology TauCeti
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.SatelliteNesting
open LeanLibrary.FullPlaneDomains LeanLibrary.PolynomialLikeReturn LeanLibrary.NestedPlaneHulls
open LeanLibrary.LogSeparation LeanLibrary.MandelbrotConnected
variable {K B : Set ℂ} {f : ℂ → ℂ}
variable {c d : ℂ}

open LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier LeanLibrary.ExteriorWitness
open LeanLibrary.CriticalReturnTests
variable {P Q : Root} {E : Set ℂ}

/-- If the entire frontier passes a test with finitely many relative
boundary exceptions, so does the interior. Otherwise a bounded open set
would have a finite boundary. -/
theorem finite_test_inside (hk : IsCompact K) (hf : ContinuousOn f K)
    (hm : MapsTo f K mandelbrotSet) (hn : ∀ d, {x ∈ K | f x = d}.Finite)
    (ht : FiniteTest mandelbrotSet B E) (hw : MapsTo f (frontier K) B) :
    MapsTo f K B := by
  let D := K \ (f ⁻¹' B)
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hi : x ∈ interior K := Classical.byContradiction fun h => hx.2 (hw ⟨subset_closure hx.1,h⟩)
    have h := (hf x hx.1).tendsto_nhdsWithin hm (ht.fails _ (hm hx.1) hx.2)
    have hh := mem_interior_iff_mem_nhds.mp hi
    rw [nhdsWithin_eq_nhds.mpr hh] at h
    exact inter_mem hh h
  have hh : frontier D ⊆ K :=
    frontier_subset_closure.trans (closure_minimal sdiff_subset hk.isClosed)
  have hi : (frontier D).Finite := by
    refine (ht.finite.biUnion (fun d _ => hn d)).subset ?_
    intro x hx
    have hx' := hh hx
    have he : f x ∈ B := Classical.byContradiction fun h =>
      hx.2 (show x ∈ interior D by rw [ho.interior_eq]; exact ⟨hx',h⟩)
    refine mem_iUnion₂.mpr ⟨f x,?_,hx',rfl⟩
    by_contra hn'
    have h := (hf x hx').tendsto_nhdsWithin hm (ht.holds _ he hn')
    obtain ⟨V,hv,hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hx.1 _ hv
    exact hz'.2 (hv' ⟨hz,hz'.1⟩)
  intro x hx
  by_contra hu
  have hall := not_inside ho ⟨x,hx,hu⟩ (finite_plane hi) Subset.rfl
    (disjoint_frontier_iff_isOpen.mpr ho).symm
  obtain ⟨z,hz⟩ := outside_hull hk
  exact hz (subset_filledHull (hall (show z ∉ frontier D from
    fun h => hz (subset_filledHull (hh h)))).1)

namespace Root

theorem finite_acts (P : Root) (d : ℂ) : {x | P.Acts x d}.Finite := by
  by_cases hn : P = cusp
  · subst P
    simp [cusp_acts]
  simp_rw [P.wake_action (frame hn).wake]
  exact finite_straightening_fiber (frame hn).wake d

theorem acts_target (hx : c ∈ P.locus) (he : P.Acts c d) : d ∈ mandelbrotSet := by
  obtain ⟨y,hy,h⟩ := hx
  exact acts_functional h he ▸ hy

theorem product_frontier (P Q : Root) (hx : c ∈ frontier (P.tune Q).locus)
    (he : P.Acts c d) : d ∈ frontier Q.locus := by
  rw [locus_frontier] at hx ⊢
  obtain ⟨y,hy,h⟩ := hx.1
  obtain ⟨z,hz,hz'⟩ := (frontier_composition P Q hx.2 y).mp h
  exact ⟨⟨y,hy,acts_functional hz he ▸ hz'⟩,acts_frontier hx.2 he⟩

theorem product_maps (P Q : Root) (hf : ContinuousOn f P.locus)
    (he : ∀ x ∈ P.locus, P.Acts x (f x)) : MapsTo f (P.tune Q).locus Q.locus := by
  have hi := P.product_subset Q
  have hm : MapsTo f (P.tune Q).locus mandelbrotSet :=
    fun x hx => acts_target (hi hx) (he x (hi hx))
  by_cases hn : Q = cusp
  · subst Q
    rw [cusp_locus]
    exact hm
  have hw := (frame hn).wake
  have hn' (d) : {x ∈ (P.tune Q).locus | f x = d}.Finite :=
    (P.finite_acts d).subset fun x hx => hx.2 ▸ he x (hi hx.1)
  intro x hx
  rw [Q.locus_eq hw]
  apply mem_iInter.mpr
  intro j
  apply finite_test_inside (P.tune Q).locus_compact (hf.mono hi) hm hn'
    (finite_return_frontier hw j) _ hx
  intro z hz
  have hh := Q.locus_compact.isClosed.frontier_subset
    (product_frontier P Q hz (he z (hi ((P.tune Q).locus_compact.isClosed.frontier_subset hz))))
  rw [Q.locus_eq hw] at hh
  exact mem_iInter.mp hh j

theorem locus_subset (P : Root) : P.locus ⊆ mandelbrotSet := by
  by_cases h : P = cusp
  · rw [h,cusp_locus]
  have hw := (frame h).wake
  rw [P.locus_eq hw]
  exact fun _ hx => ((return_locus_compact hw).2.1 hx).1

theorem product_lift (P Q : Root) (hd : d ∈ frontier Q.locus) :
    (P.onFrontier ⟨d,((Q.locus_frontier ▸ hd) : d ∈ Q.locus ∩ frontier mandelbrotSet).2⟩ : ℂ)
      ∈ frontier (P.tune Q).locus := by
  rw [locus_frontier] at hd
  let y : ↥(frontier mandelbrotSet) := ⟨d,hd.2⟩
  let x := P.onFrontier y
  obtain ⟨z,hz,h⟩ := hd.1
  rw [locus_frontier]
  exact ⟨⟨z,hz,(frontier_composition P Q x.property z).mpr ⟨_,P.onFrontier_spec y,h⟩⟩,x.property⟩

/-- All parameters of the suffix locus are realized in the product locus,
also for targets interior to the suffix locus. -/
theorem product_image (P Q : Root) (hf : ContinuousOn f P.locus)
    (he : ∀ x ∈ P.locus, P.Acts x (f x)) : f '' (P.tune Q).locus = Q.locus := by
  let K := (P.tune Q).locus
  have hm := product_maps P Q hf he
  let F : K → Q.locus := fun x => ⟨f x,hm x.property⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono (P.product_subset Q))).subtype_mk _
  let Y : ↥(frontier Q.locus) → ↥(frontier mandelbrotSet) := fun d =>
    ⟨d,((Q.locus_frontier ▸ d.property) : (d:ℂ) ∈ Q.locus ∩ frontier mandelbrotSet).2⟩
  let G : ↥(frontier Q.locus) → K := fun d =>
    ⟨P.onFrontier (Y d),(P.tune Q).locus_compact.isClosed.frontier_subset
      (P.product_lift Q d.property)⟩
  have hY : Continuous Y := continuous_subtype_val.subtype_mk _
  have hG : Continuous G :=
    (continuous_subtype_val.comp (P.continuous_onFrontier.comp hY)).subtype_mk _
  have hu := onto_of_frontier_section (P.tune Q).locus_compact (P.tune Q).locus_connected
    (connected_complement (P.tune Q).locus_subset (P.tune Q).locus_filled)
    Q.locus_compact hF hG (fun z => acts_functional
      (he _ (P.product_subset Q (G z).property)) (P.onFrontier_spec (Y z)))
  refine subset_antisymm hm.image_subset ?_
  intro z hz
  obtain ⟨x,hx⟩ := hu ⟨z,hz⟩
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

end Root

open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits
variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

theorem continuous_level (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    ContinuousOn (levelMap S i) (levelLocus S i) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (levelLocus S i).domRestrict (levelMap S i) =
      Subtype.val ∘ parameter (S i).data.wake := by
    funext x
    exact (levelMap_iff x.property).mpr (parameter_spec (S i).data.wake x)
  rw [he]
  exact continuous_subtype_val.comp (continuous_straightening _)

theorem whole_level_image (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (T : ShiftSectors S i) (k : ℕ) :
    levelMap S i '' levelLocus S (i+k+1) = levelLocus T k := by
  rw [← tower_locus,← tower_locus,← tower_product h S i T]
  apply Root.product_image
  · rw [tower_locus]
    exact continuous_level S i
  rw [tower_locus]
  exact fun _ hx => ((towerRoot S i).wake_action (S i).data.wake).mpr (levelMap_spec hx)

/-- The shifted intersection is exactly the image of the original
intersection, including any hypothetical interior parameters. -/
theorem whole_limit_image (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (T : ShiftSectors S i) :
    levelMap S i '' (⋂ j, levelLocus S j) = ⋂ k, levelLocus T k := by
  ext d
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine mem_iInter.mpr fun k => ?_
    rw [← whole_level_image h S i T]
    exact mem_image_of_mem _ (mem_iInter.mp hx _)
  intro hd
  let A (k : ℕ) := levelLocus S (i+k+1) ∩ levelMap S i ⁻¹' {d}
  have hc (k : ℕ) : IsClosed (A k) :=
    ((continuous_level S i).mono (level_nesting h S (show i ≤ i+k+1 by omega))).preimage_isClosed_of_isClosed
      (return_locus_compact (S (i+k+1)).data.wake).1.isClosed isClosed_singleton
  have hn (k : ℕ) : (A k).Nonempty := by
    have hu := mem_iInter.mp hd k
    rw [← whole_level_image h S i T] at hu
    obtain ⟨x,hx,he⟩ := hu
    exact ⟨x,hx,he⟩
  have ha (k : ℕ) : A (k+1) ⊆ A k :=
    inter_subset_inter (level_nesting h S (show i+k+1 ≤ i+(k+1)+1 by omega)) Subset.rfl
  have hk : IsCompact (A 0) := (return_locus_compact (S (i+0+1)).data.wake).1.of_isClosed_subset
    (hc 0) inter_subset_left
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A ha hn hk hc
  exact ⟨x,mem_iInter.mpr (fun k => level_nesting h S (show k ≤ i+k+1 by omega)
    (mem_iInter.mp hx k).1),(mem_iInter.mp hx 0).2⟩

end LeanLibrary.Tuning

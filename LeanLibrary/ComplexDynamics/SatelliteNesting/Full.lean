module

public import LeanLibrary.ComplexDynamics.SatelliteNesting.Local
public import LeanLibrary.ComplexDynamics.SatelliteNesting.Composition

/-!
# Fullness of the orbit loci and the satellite limit continuum
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.ExteriorWitness LeanLibrary.FiniteReturnFrontier LeanLibrary.FullPlaneDomains
open LeanLibrary.HyperbolicComponents LeanLibrary.MarkedWake LeanLibrary.RayExceptions
open LeanLibrary.ReturnLocus LeanLibrary.SatelliteTower LeanLibrary.FiniteCutCore
open LeanLibrary.SimplePhases LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.MilnorGeometry

variable {c r : ℂ} {m : ℕ} {a b : ℝ} {K : Set ℂ}
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ roots i}

open TauCeti LeanLibrary.NestedPlaneHulls LeanLibrary.NoIsolatedTips
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.DiskRadical LeanLibrary.FiniteFrontierTests

theorem exterior_parameters : IsPreconnected (mandelbrotSetᶜ : Set ℂ) := by
  have he : mandelPoint '' puncturedBall = escapingParameters :=
    Subset.antisymm mandel_maps.image_subset (fun c hc =>
      ⟨_,parameter_bijection.mapsTo hc,mandel_left hc⟩)
  change IsPreconnected escapingParameters
  rw [← he]
  exact (punctured_disk_connected polar_disk).image _ (fun z hz =>
    (mandel_regular hz).1.continuousAt.continuousWithinAt)

theorem mandelbrot_full : filledHull mandelbrotSet = mandelbrotSet :=
  filledHull_eq_self exterior_parameters (unbounded_exterior isCompact_mandelbrotSet.isBounded)

/-- A bounded complementary region would have to lie in the Mandelbrot
set. Its entire frontier would then consist of exceptional parameters. -/
theorem finite_test_full {E : Set ℂ} (ht : FiniteTest mandelbrotSet K E) :
    filledHull K = K := by
  let B := filledHull K \ K
  have hk := (test_compact isCompact_mandelbrotSet ht).isClosed
  have hi := filledHull_mono ht.subset
  rw [mandelbrot_full] at hi
  have ho : IsOpen B := hk.isOpen_filledHull_sdiff
  have hf : frontier B ⊆ K := hk.frontier_filledHull_sdiff_subset
  have he : frontier B ⊆ E := by
    intro z hz
    by_contra hn
    obtain ⟨V,hv,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ht.holds z (hf hz) hn)
    obtain ⟨w,hw,hb⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz) V hv
    exact hb.2 (hs ⟨hw,hi hb.1⟩)
  refine Subset.antisymm ?_ subset_filledHull
  intro z hz
  by_contra hn
  have hall := not_inside ho ⟨z,hz,hn⟩ (finite_plane (ht.finite.subset he)) Subset.rfl
    (disjoint_frontier_iff_isOpen.mpr ho).symm
  obtain ⟨w,hw⟩ := outside_hull isCompact_mandelbrotSet
  rw [mandelbrot_full] at hw
  exact hw (hi (hall (show w ∉ frontier B from fun h => hw (ht.subset (hf h)))).1)

theorem full_intersection {ι : Type*} (L : ι → Set ℂ) (h : ∀ i, filledHull (L i) = L i) :
    filledHull (⋂ i, L i) = ⋂ i, L i := by
  refine Subset.antisymm (subset_iInter fun i => ?_) subset_filledHull
  exact (filledHull_mono (iInter_subset L i)).trans (h i).le

theorem locus_full (h : WakeData a b m r) :
    filledHull (returnLocus a b m r) = returnLocus a b m r :=
  full_intersection _ fun j => finite_test_full (finite_return_frontier h j)

theorem compact_component_full (hk : IsCompact K) (hf : filledHull K = K) (c : ℂ) :
    filledHull (connectedComponentIn K c) = connectedComponentIn K c := by
  let C := connectedComponentIn K c
  let B := filledHull C \ C
  have hC := (compact_component hk c).isClosed
  have ho : IsOpen B := hC.isOpen_filledHull_sdiff
  have hi : B ⊆ K := sdiff_subset.trans
    ((filledHull_mono (connectedComponentIn_subset K c)).trans hf.le)
  refine Subset.antisymm ?_ subset_filledHull
  intro z hz
  by_contra hn
  have hb : z ∈ B := ⟨hz,hn⟩
  obtain ⟨w,hw,hne⟩ := component_hits_exterior ho (hk.isBounded.subset hi) hb
  have he : w ∈ frontier B :=
    ⟨closure_mono (connectedComponentIn_subset _ _) hw,fun h => hne (interior_subset h)⟩
  have hwC := hC.frontier_filledHull_sdiff_subset he
  have hp : IsPreconnected (closure (connectedComponentIn B z)) :=
    isPreconnected_connectedComponentIn.closure
  apply hn
  rw [connectedComponentIn_eq hwC]
  exact hp.subset_connectedComponentIn hw
    (closure_minimal ((connectedComponentIn_subset B z).trans hi) hk.isClosed)
    (subset_closure (mem_connectedComponentIn hb))

theorem central_full (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    filledHull (central S i) = central S i :=
  compact_component_full (return_locus_compact (S i).data.wake).1 (locus_full (S i).data.wake) _

theorem central_limit_full (S : ∀ i, LevelSector p H θ roots i) :
    filledHull (⋂ i, central S i) = ⋂ i, central S i :=
  full_intersection _ (central_full S)

theorem connected_complement (hi : K ⊆ mandelbrotSet) (hf : filledHull K = K) :
    IsConnected Kᶜ := by
  obtain ⟨w,hw⟩ := outside_hull isCompact_mandelbrotSet
  rw [mandelbrot_full] at hw
  have hw' : w ∈ Kᶜ := fun h => hw (hi h)
  have he : connectedComponentIn Kᶜ w = Kᶜ := by
    refine Subset.antisymm (connectedComponentIn_subset _ _) ?_
    intro z hz
    have hu : ¬ connectedComponentIn Kᶜ z ⊆ mandelbrotSet := by
      intro hh
      exact hz (hf.le (mem_filledHull_iff.mpr (isCompact_mandelbrotSet.isBounded.subset hh)))
    obtain ⟨v,hv,hm⟩ := not_subset.mp hu
    have hv' := exterior_parameters.subset_connectedComponentIn
      (show w ∈ mandelbrotSetᶜ from hw) (compl_subset_compl.mpr hi) hm
    rw [connectedComponentIn_eq hv',← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hz
  exact he ▸ isConnected_connectedComponentIn_iff.mpr hw'

theorem portrait_complement (h : WakeData a b m r) :
    IsConnected (portraitLocus a b m r)ᶜ := by
  rw [portrait_locus_eq h]
  exact connected_complement (fun _ hz => ((return_locus_compact h).2.1 hz).1) (locus_full h)

/-- The continuum singled out by the central components is itself a
whole component of the set of parameters satisfying all orbit tests. -/
theorem limit_component (h : SatelliteChain p H θ roots)
    (hc : c ∈ ⋂ i, central S i) :
    (⋂ i, central S i) = connectedComponentIn (⋂ i, levelLocus S i) c := by
  have hi : ∀ i, central S i ⊆ levelLocus S i := fun i => connectedComponentIn_subset _ _
  refine Subset.antisymm ((central_limit h S).2.1.isPreconnected.subset_connectedComponentIn hc
    (iInter_mono hi)) (subset_iInter fun i => ?_)
  have he : c ∈ connectedComponentIn (levelLocus S i) (roots i) := mem_iInter.mp hc i
  exact (connectedComponentIn_mono c (iInter_subset _ i)).trans (connectedComponentIn_eq he).ge

/-- All conclusions here precede any shrinking estimate. -/
theorem satellite_continuum (h : SatelliteChain p H θ roots) (S : ∀ i, LevelSector p H θ roots i) :
    let C := ⋂ i, central S i
    IsCompact C ∧ IsConnected C ∧ IsConnected Cᶜ ∧
      ∀ c ∈ C, cutCore mandelbrotSet c ⊆ C ∧
        C = connectedComponentIn (⋂ i, levelLocus S i) c ∧
        ∀ i, SimplyRenormalizable (p (i+1)) c := by
  obtain ⟨hk,hh,ht⟩ := central_limit h S
  refine ⟨hk,hh,connected_complement (fun z hz =>
    (limit_inside h S 0 (ht z hz).1).1) (central_limit_full S),?_⟩
  intro c hc
  refine ⟨subset_iInter (fun i => ?_),limit_component h hc,(ht c hc).2⟩
  have hp (j : ℕ) : c ∈ connectedComponentIn (levelLocus S j) (roots j) := mem_iInter.mp hc j
  have hs : ∀ j, c ∈ levelLocus S j := fun j => connectedComponentIn_subset _ _ (hp j)
  have hn := (earlier_level h (hs (i+1)) (Nat.lt_succ_self i)).2
  exact (deep_core (deep_of_levels h S hs) (S i).data.wake (hs i) hn).trans
    (connectedComponentIn_eq (hp i)).ge

end LeanLibrary.SatelliteNesting

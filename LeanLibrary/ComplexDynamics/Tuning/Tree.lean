module

public import LeanLibrary.ComplexDynamics.Tuning.Itinerary

/-! No collisions across different satellite addresses above a fixed seed component. -/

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

variable {p' : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ' : ℕ → ℚ} {roots' : ℕ → ℂ}
  {i' j' : ℕ} {S' : ∀ i, LevelSector p' B' θ' roots' i}

/-- The two source points may use unrelated continuations, depths
and choices of sectors. Only the initial component and period agree. -/
theorem tree_injective (h : SatelliteChain p B θ roots)
    (h' : SatelliteChain p' B' θ' roots')
    (h0 : p (i+1) = p' (i'+1)) (hb : B (i+1) = B' (i'+1))
    (hc : c ∈ chainFrom B (i+1)) (hw : w ∈ chainFrom B' (i'+1))
    (hg : LevelGraph S i c d) (hg' : LevelGraph S' i' w d) : c = w := by
  rw [chain_succ] at hc hw
  obtain ⟨j,hj,hc,hn⟩ := choose_level h hc
  obtain ⟨l,hl,hw,hm⟩ := choose_level h' hw
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  obtain ⟨G,hG,h2⟩ := rooted_chart (S' l).data.root
  obtain ⟨t,ht,htc,hu⟩ := descendant_label h hg hj hc hn hF h1
  obtain ⟨u,hv,huw,hv'⟩ := descendant_label h' hg' hl hw hm hG h2
  obtain ⟨hp,rfl⟩ := unique_label (reduced_positive h hj) (reduced_positive h' hl) ht hv hu hv'
  have hx := (levelMap_iff (level_nesting h S hj (level_capture S j hc))).mpr hg
  have hy := (levelMap_iff (level_nesting h' S' hl (level_capture S' l hw))).mpr hg'
  obtain ⟨hs,he,_⟩ := component_image h S hj
  obtain ⟨hs',he',_⟩ := component_image h' S' hl
  have ha := he.subset (mem_image_of_mem (levelMap S i) hc)
  have ha' := he'.subset (mem_image_of_mem (levelMap S' i') hw)
  rw [hp] at hs
  rw [hx] at ha
  rw [hy] at ha'
  obtain ⟨hq,hb'⟩ := (branches_iff h h' S S' h0 hb hj hl).mpr ⟨hp,same_child hs hs' ha ha'⟩
  rw [← (S j).length,hq,hb',(S' l).length] at hF
  exact htc.symm.trans ((chart_germ hF hG ht).eq_of_nhds.trans huw)

theorem tree_consistent (h : SatelliteChain p B θ roots)
    (h' : SatelliteChain p' B' θ' roots')
    (h0 : p (i+1) = p' (i'+1)) (hb : B (i+1) = B' (i'+1))
    (hc : c ∈ chainFrom B (i+1)) (hw : c ∈ chainFrom B' (i'+1))
    (hg : LevelGraph S i c d) (hg' : LevelGraph S' i' c w) : d = w := by
  by_cases hr : c = roots i
  · obtain ⟨f,hf⟩ := uniformization_closed (chain_component h (i+1))
    have hx := chart_root h hf
    rw [hb,h0] at hf
    have hr' := hr.trans (hx.symm.trans (chart_root h' hf))
    exact ((show StraightensTo _ _ _ _ _ _ from hg).resolve_right (fun k => k.1 hr)).2.trans
      ((show StraightensTo _ _ _ _ _ _ from hg').resolve_right (fun k => k.1 hr')).2.symm
  rw [chain_succ] at hc hw
  obtain ⟨j,hj,hc,hn⟩ := choose_level h hc
  obtain ⟨l,hl,hw,hm⟩ := choose_level h' hw
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  obtain ⟨G,hG,h2⟩ := rooted_chart (S' l).data.root
  obtain ⟨t,ht,htc,_⟩ := descendant_label h hg hj hc hn hF h1
  obtain ⟨u,hv,huc,_⟩ := descendant_label h' hg' hl hw hm hG h2
  have hn' : t ≠ 1 := by
    rintro rfl
    have hx := htc.symm.trans h1
    rcases hj.eq_or_lt with rfl | hj
    · exact hr hx
    · exact hn hj.ne' hx
  have hm' : u ≠ 1 := by
    rintro rfl
    have hx := huc.symm.trans h2
    rcases hl.eq_or_lt with rfl | hl
    · obtain ⟨f,hf⟩ := uniformization_closed (chain_component h (i+1))
      have hy := chart_root h hf
      rw [hb,h0] at hf
      exact hr (hx.trans ((chart_root h' hf).symm.trans hy))
    · exact hm hl.ne' hx
  have hL := (hF.multiplier _ ht hn' _ hc).mpr htc
  have hR := (hG.multiplier _ hv hm' _ hw).mpr huc
  rw [← (S j).length] at hL
  rw [← (S' l).length] at hR
  obtain ⟨hp,rfl⟩ := unique_label (all_positive h _) (all_positive h' _) ht hv hL hR
  have hs := chain_component h (j+1)
  rw [hp] at hs
  obtain ⟨hq,hb'⟩ := (branches_iff h h' S S' h0 hb hj hl).mp
    ⟨hp,same_child hs (chain_component h' _) hc hw⟩
  obtain ⟨hs,_,he⟩ := component_image h S hj
  obtain ⟨g,hg₀⟩ := uniformization_closed hs
  have hu := he F g hF h1 hg₀ ht
  rw [hq,hb'] at hg₀
  have hv := (component_image h' S' hl).2.2 G g hG h2 hg₀ ht
  rw [comp_apply,htc,(levelMap_iff (level_nesting h S hj (level_capture S j hc))).mpr hg] at hu
  rw [comp_apply,huc,(levelMap_iff (level_nesting h' S' hl (level_capture S' l hw))).mpr hg'] at hv
  exact hu.trans hv.symm

end LeanLibrary.Tuning

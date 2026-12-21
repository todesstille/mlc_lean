module

public import LeanLibrary.ComplexDynamics.Schleicher.OrbitAvoidance

/-! A finite invariant family of dynamical cuts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root LeanLibrary.OrbitCut
open LeanLibrary.GapParameters LeanLibrary.TrappedReturn LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.OrientedSectors LeanLibrary.ExteriorSector
open LeanLibrary.SectorComponents LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.SectorBiholomorphism LeanLibrary.RayComplement LeanLibrary.SectorExterior
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.RayReturn
open LeanLibrary.ClosedReturnMap LeanLibrary.DisjointSheets

variable {x : ℂ} {B : Set ℂ} {α β : ℝ} {c w : ℂ} {m : ℕ} {K : Set ℂ} {V : Set ℂ}

/-- Remove the forward images of a closed set returning to itself.
The open complement is invariant under every inverse branch. -/
theorem finite_barrier (hB : IsClosed B) (hp : MapsTo ((quadraticMap c)^[m+1]) B B) :
    ∃ V : Set ℂ, IsOpen V ∧ V ⊆ Bᶜ ∧ (quadraticMap c) ⁻¹' V ⊆ V ∧
      ∀ z, (∀ j : ℕ, (quadraticMap c)^[j] z ∉ B) → z ∈ V := by
  let V := ⋂ j ∈ Iic m, ((quadraticMap c)^[j] '' B)ᶜ
  have hh : V ⊆ Bᶜ := fun z hz hb => mem_iInter₂.mp hz 0 (Nat.zero_le m) ⟨z,hb,rfl⟩
  refine ⟨V,(finite_Iic m).isOpen_biInter fun j _ =>
    ((iterate_proper c j).isClosedMap _ hB).isOpen_compl,hh,?_,?_⟩
  · intro z hz
    refine mem_iInter₂.mpr fun j hj => ?_
    rintro ⟨y,hy,rfl⟩
    change quadraticMap c ((quadraticMap c)^[j] y) ∈ V at hz
    rw [← iterate_succ_apply' (quadraticMap c) j y] at hz
    rcases (show j ≤ m from hj).eq_or_lt with rfl|hl
    · exact hh hz (hp hy)
    exact mem_iInter₂.mp hz (j+1) hl ⟨_,hy,rfl⟩
  intro z hz
  refine mem_iInter₂.mpr fun j hj => ?_
  rintro ⟨y,hy,rfl⟩
  apply hz (m+1-j)
  rw [← iterate_add_apply,Nat.sub_add_cancel (Nat.le_succ_of_le hj)]
  exact hp hy

theorem gap_barrier (hc : c ∈ mandelbrotSet)
    (h : CharacteristicGap c (seriesAt c) x α β m) :
    ∃ V : Set ℂ, IsOpen V ∧ V ⊆ offPair (seriesAt c) (direction α) (direction β) x ∧
      (quadraticMap c) ⁻¹' V ⊆ V ∧ ∀ z ∈ filled c,
        (∀ j : ℕ, (quadraticMap c)^[j] z ≠ x) → z ∈ V := by
  let B := (offPair (seriesAt c) (direction α) (direction β) x)ᶜ
  have hB : IsClosed B := by
    unfold B
    rw [sector_split h.landing (direction_width h.lower h.upper)]
    exact ((sector_is_open h.landing).union (sector_is_open (reverse_data h.landing))).isClosed_compl
  have hp : MapsTo ((quadraticMap c)^[m+1]) B B := by
    unfold B
    rw [trace_pair h.landing]
    intro z hz
    rcases hz with rfl | (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact Or.inl (by rw [iterate_succ_apply']; exact return_tip h)
    · exact Or.inr (Or.inl ⟨_,mul_pos (by positivity) ht,
        (ray_step (chosen_chart hc).toExternalSeries (direction_norm _)
          (period_of_return h.leftReturn).2 ht).symm⟩)
    exact Or.inr (Or.inr ⟨_,mul_pos (by positivity) ht,
      (ray_step (chosen_chart hc).toExternalSeries (direction_norm _)
        (period_of_return h.rightReturn).2 ht).symm⟩)
  obtain ⟨V,ho,hi,hu,he⟩ := finite_barrier hB hp
  refine ⟨V,ho,?_,hu,fun z hz hn => he z fun j hb => hb
    (filled_off_pair h.landing.left h.landing.right ((filled_iter_iff c z j).mpr hz) (hn j))⟩
  simpa only [B,compl_compl] using hi

/-- Pull a whole connected set back on a single sheet. The sheet is
selected at a marked point. Forward invariance of the excluded rays
keeps the inverse in the required component. -/
theorem inverse_itinerary (h : CharacteristicGap c (seriesAt c) x α β m)
    (hi : V ⊆ offPair (seriesAt c) (direction α) (direction β) x)
    (hu : (quadraticMap c) ⁻¹' V ⊆ V) (hk : IsPreconnected K) (hw : w ∈ K)
    (hs : ∀ j, MapsTo ((quadraticMap c)^[j]) K V)
    (hn : ∀ j, (quadraticMap c)^[j] w ∉ characteristicSector (seriesAt c) x α β)
    (k : ℕ) :
    let U := connectedComponentIn V ((quadraticMap c)^[k] w)
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ MapsTo G U (connectedComponentIn V w) ∧
      RightInvOn G ((quadraticMap c)^[k]) U ∧ LeftInvOn G ((quadraticMap c)^[k]) K := by
  let f := quadraticMap c
  let W := fun j : ℕ => connectedComponentIn V (f^[j] w)
  have he (j : ℕ) : f^[j] w ∈ W j := mem_connectedComponentIn (hs j hw)
  have hv (j : ℕ) : W j ⊆ V := connectedComponentIn_subset _ _
  let Y := oppositeSector (seriesAt c) x α β
  have hy (j : ℕ) : W j ⊆ Y := by
    have H := sector_split h.landing (direction_width h.lower h.upper)
    exact cut_connected isPreconnected_connectedComponentIn ((hv j).trans hi)
      (H.trans (union_comm _ _)) (sector_is_open (reverse_data h.landing))
      (sector_is_open h.landing) (sector_disjoint _ _ _ _)
      ⟨_,he j,((H.subset (hi (hs j hw))).resolve_left (hn j))⟩
  have hm (j : ℕ) : MapsTo (f^[j]) K (W j) := by
    have hc := hk.image (f^[j]) ((iterate_proper c j).continuous.continuousOn)
    exact image_subset_iff.mp (hc.subset_connectedComponentIn (mem_image_of_mem _ hw)
      (image_subset_iff.mpr (hs j)))
  induction k with
  | zero => exact ⟨id,differentiableOn_id,mapsTo_id _,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨G,hG,hg,hr,hl⟩ := ih
    obtain ⟨T,ht,ht'⟩ : ∃ T, ConformalStep c T Y ∧ f^[k] '' K ⊆ T := by
      obtain ⟨a,b,ha,hb⟩ := cut_sheets h
      have hh : f^[k] '' K ⊆ f ⁻¹' Y := by
        rintro _ ⟨z,hz,rfl⟩
        change f (f^[k] z) ∈ Y
        rw [← iterate_succ_apply' f]
        exact hy _ (hm _ hz)
      rw [show f ⁻¹' Y = _ from ha] at hh
      have hc := hk.image (f^[k]) ((iterate_proper c k).continuous.continuousOn)
      rcases one_sheet a.source b.source (hb.mono subset_closure subset_closure) hc hh with H|H
      · exact ⟨_,a,H⟩
      exact ⟨_,b,H⟩
    let B := invFunOn f T
    have hd : DifferentiableOn ℂ B (W (k+1)) := ht.inverse.differentiableOn.mono (hy _)
    have h₁ : ∀ z ∈ K, B (f^[k+1] z) = f^[k] z := by
      intro z hz
      rw [iterate_succ_apply']
      exact ht.bijective.invOn_invFunOn.1 (ht' (mem_image_of_mem _ hz))
    have h₂ : RightInvOn B f (W (k+1)) := fun z hz => ht.bijective.invOn_invFunOn.2 (hy _ hz)
    have ht'' : MapsTo B (W (k+1)) (W k) := by
      have hc := (show IsPreconnected (W (k+1)) from
        isPreconnected_connectedComponentIn).image B hd.continuousOn
      apply image_subset_iff.mp
      apply hc.subset_connectedComponentIn ⟨_,he _,h₁ w hw⟩
      rintro _ ⟨z,hz,rfl⟩
      apply hu
      change f (B z) ∈ V
      exact (h₂ hz).symm ▸ hv _ hz
    refine ⟨G ∘ B,hG.comp hd ht'',hg.comp ht'',?_,?_⟩
    · intro z hz
      change f^[k+1] (G (B z)) = z
      rw [iterate_succ_apply',hr (ht'' hz),h₂ hz]
    intro z hz
    change G (B (f^[k+1] z)) = z
    rw [h₁ z hz]
    exact hl hz

end LeanLibrary.Schleicher

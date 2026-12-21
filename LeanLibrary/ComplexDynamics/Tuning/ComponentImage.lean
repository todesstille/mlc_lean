module

public import LeanLibrary.ComplexDynamics.Tuning.ChainContinuity

/-! Exact images of satellite components under the straightening of any earlier level. -/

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

variable {G' : ℂ → ℂ}

theorem chart_image (hF : DiskChart n J F) :
    F '' disk = J ∧ F '' closedDisk = closure J ∧ ContinuousOn F closedDisk := by
  obtain ⟨U,_,hs,ha,_⟩ := hF.holomorphic
  obtain ⟨e,he⟩ := hF.homeo
  refine ⟨Subset.antisymm hF.inside.backward.image_subset (fun c hc =>
    ⟨_,hF.inside.forward hc,hF.inside.left hc⟩),Subset.antisymm ?_ ?_,
    ha.continuousOn.mono hs⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact he ⟨t,ht⟩ ▸ (e ⟨t,ht⟩).property
  intro c hc
  obtain ⟨t,ht⟩ := e.surjective ⟨c,hc⟩
  exact ⟨_,t.property,(he t).symm.trans (congrArg Subtype.val ht)⟩

/-- It suffices to identify the multiplier on the open disk. Its
connected image is in a single period component. The component chart
then forces every value on the closed disk, even the root. -/
theorem chart_recognition (hn : 0 < n) (hG : ContinuousOn G' closedDisk)
    (hr : ∀ t ∈ disk, LeanLibrary.ClosedComponents.Realizes n (G' t) t) :
    IsComponent n (G' '' disk) ∧ G' '' closedDisk = closure (G' '' disk) ∧
    ∀ g, DiskChart n (G' '' disk) g → EqOn G' g closedDisk := by
  have hs : disk ⊆ closedDisk := ball_subset_closedBall
  have ht (t : ℂ) (ht : t ∈ disk) : t ≠ 1 := by
    rintro rfl
    simp [disk] at ht
  have hL : G' '' disk ⊆ locus n := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨z,hz,hv⟩ := hr t ht
    exact ⟨z,hn,hz,by rw [hv]; simpa [disk] using ht⟩
  have hz : G' 0 ∈ G' '' disk := mem_image_of_mem _ (by simp [disk])
  let D := region n (G' 0)
  have hc : IsComponent n D := ⟨_,hL hz,rfl⟩
  have hi : G' '' disk ⊆ D :=
    ((isConnected_ball (by norm_num : (0:ℝ) < 1)).2.image _ (hG.mono hs)).subset_connectedComponentIn hz hL
  have he (g : ℂ → ℂ) (hg : DiskChart n D g) : EqOn G' g closedDisk := by
    have hu : EqOn G' g disk := fun t h =>
      ((hg.multiplier t (hs h) (ht t h) _ (subset_closure (hi (mem_image_of_mem _ h)))).mp
        (hr t h)).symm
    exact hu.of_subset_closure hG (chart_image hg).2.2 hs
      (by rw [disk,closure_ball _ one_ne_zero]; exact Subset.rfl)
  obtain ⟨g,hg⟩ := uniformization_closed hc
  have hD : G' '' disk = D := (image_congr ((he g hg).mono hs)).trans (chart_image hg).1
  rw [hD]
  exact ⟨hc,(image_congr (he g hg)).trans (chart_image hg).2.1,he⟩

def reducedPeriod (p : ℕ → ℕ) (i j : ℕ) := p (j+1) / p (i+1)

theorem reduced_positive (h : SatelliteChain p B θ roots) (hij : i ≤ j) :
    0 < reducedPeriod p i j :=
  Nat.div_pos ((all_strict h (all_positive h)).monotone (Nat.succ_le_succ hij))
    (all_positive h _)

theorem level_multiplier (h : SatelliteChain p B θ roots) (hij : i ≤ j)
    (S : ∀ i, LevelSector p B θ roots i)
    (hF : DiskChart ((S j).m+1) (B (j+1)) F) (h1 : F 1 = roots j)
    (ht : t ∈ closedDisk) (hn : t ≠ 1) :
    LeanLibrary.ClosedComponents.Realizes (reducedPeriod p i j) (levelMap S i (F t)) t := by
  have hc := diskChart_mem hF ht
  have hg := levelMap_spec (level_nesting h S hij (level_capture S j hc))
  have hr : F t ≠ roots j := fun he => hn (diskChart_inj hF ht
    (by simp [closedDisk] : (1:ℂ) ∈ closedDisk) (he.trans h1.symm))
  obtain ⟨u,hu,he,hl⟩ := descendant_label h hg hij hc (fun _ => hr) hF h1
  exact diskChart_inj hF hu ht he ▸ hl

/-- The target is a whole hyperbolic component of the divided period.
Straightening respects its closed multiplier coordinate pointwise. -/
theorem component_image (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hij : i ≤ j) :
    IsComponent (reducedPeriod p i j) (levelMap S i '' B (j+1)) ∧
    levelMap S i '' closure (B (j+1)) = closure (levelMap S i '' B (j+1)) ∧
    ∀ F g : ℂ → ℂ, DiskChart ((S j).m+1) (B (j+1)) F → F 1 = roots j →
      DiskChart (reducedPeriod p i j) (levelMap S i '' B (j+1)) g →
        EqOn (levelMap S i ∘ F) g closedDisk := by
  have work (F : ℂ → ℂ) (hF : DiskChart ((S j).m+1) (B (j+1)) F) (h1 : F 1 = roots j) := by
    obtain ⟨hs,ht,hc⟩ := chart_image hF
    have hu := (component_continuous h S hij).comp hc
      (show MapsTo F closedDisk (closure (B (j+1))) from fun _ ht => diskChart_mem hF ht)
    have he := chart_recognition (reduced_positive h hij) hu fun t ht =>
      level_multiplier h hij S hF h1 (ball_subset_closedBall ht)
        (by rintro rfl; simp [disk] at ht)
    rw [Set.image_comp,Set.image_comp,hs,ht] at he
    exact he
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  have hh := work F hF h1
  exact ⟨hh.1,hh.2.1,fun f g hf h1 => (work f hf h1).2.2 g⟩

theorem descendant_homeomorphism (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hij : i ≤ j) :
    ∃ T : closure (B (j+1)) ≃ₜ closure (levelMap S i '' B (j+1)),
      ∀ c, ∀ d : ℂ, (T c : ℂ) = d ↔ LevelGraph S i c d := by
  obtain ⟨hc,_,he⟩ := component_image h S hij
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  obtain ⟨g,hg⟩ := uniformization_closed hc
  obtain ⟨u,hu⟩ := hF.homeo
  obtain ⟨v,hv⟩ := hg.homeo
  refine ⟨u.symm.trans v,?_⟩
  intro c d
  obtain ⟨t,rfl⟩ := u.surjective c
  rw [← levelMap_iff (level_nesting h S hij (level_capture S j (u t).property))]
  change (v (u.symm (u t)) : ℂ) = d ↔ _
  rw [u.symm_apply_apply,hv,hu,← he F g hF h1 hg t.property]
  rfl

end LeanLibrary.Tuning

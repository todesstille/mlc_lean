module

public import LeanLibrary.ComplexDynamics.Tuning.AddressLimit

/-! A limit of an address cannot be a point of any of its closed components. -/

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

open LeanLibrary.ClosedWake

theorem limit_skips_cardioid (h : SatelliteChain p B θ roots)
    (hc : c ∈ addressLimit B) : c ∉ closure mainCardioid := by
  obtain ⟨S⟩ := tower_exists h
  have hl := chain_capture h S 1 (mem_iInter.mp hc 2)
  have hw : c ∈ sectorBody S 1 := (return_locus_compact (S 1).data.wake).2.1 hl
  exact fun h0 => wake_misses_cardioid (S 0).data.wake h0
    (deeper_body h S (Nat.zero_lt_succ 0) hw).2

theorem limit_separate (h : SatelliteChain p B θ roots)
    (hc : c ∈ addressLimit B) (i : ℕ) : c ∉ closure (B (i+1)) := by
  obtain ⟨S⟩ := tower_exists h
  have hm := mem_image_of_mem (levelMap S i) hc
  rw [address_image h S i] at hm
  intro hi
  apply limit_skips_cardioid (shifted_chain h S i) hm
  rw [← starting_image S i,← (component_image h S le_rfl).2.1]
  exact mem_image_of_mem _ hi

theorem limit_skips_chain (h : SatelliteChain p B θ roots)
    (h0 : B 0 = mainCardioid) (hc : c ∈ addressLimit B) : c ∉ chainFrom B 0 := by
  intro he
  obtain ⟨_|j,_,hj⟩ := mem_iUnion₂.mp he
  · rw [h0] at hj
    exact limit_skips_cardioid h hc hj
  exact limit_separate h hc j hj

/-- All additional points of the closure are limits of arbitrarily
deep components. This step is purely topological. -/
theorem closure_chain (B : ℕ → Set ℂ) (i : ℕ) :
    closure (chainFrom B i) = chainFrom B i ∪ addressLimit B := by
  apply Subset.antisymm _ (union_subset subset_closure (iInter_subset _ i))
  intro c hc
  by_cases hn : c ∈ chainFrom B i
  · exact Or.inl hn
  right
  have hk (j : ℕ) : c ∈ closure (chainFrom B (i+j)) := by
    induction j with
    | zero => exact hc
    | succ j ih =>
      have he : chainFrom B (i+j) ⊆ closure (B (i+j)) ∪ chainFrom B (i+j+1) := by
        intro x hx
        obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
        rcases hk.eq_or_lt with rfl | hk
        · exact Or.inl hx
        exact Or.inr (mem_iUnion₂.mpr ⟨k,hk,hx⟩)
      have ht := closure_mono he ih
      rw [closure_union,closure_closure] at ht
      exact ht.resolve_left fun hx => hn (mem_iUnion₂.mpr ⟨i+j,Nat.le_add_right _ _,hx⟩)
  exact mem_iInter.mpr fun j => closure_mono (chain_anti B (Nat.le_add_left _ _)) (hk j)

theorem tail_fiber (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hc : c ∈ chainFrom B (i+1))
    (hd : d ∈ closure (chainFrom B (i+1))) (he : levelMap S i c = levelMap S i d) : c = d := by
  rw [closure_chain] at hd
  rcases hd with hd | hd
  · have hg := levelMap_spec (chain_capture h S i (subset_closure hc))
    have hg' := levelMap_spec (chain_capture h S i (subset_closure hd))
    rw [chain_succ] at hc hd
    exact level_unique h hc hd (he ▸ hg) hg'
  · have hu := mem_image_of_mem (levelMap S i) hd
    rw [address_image h S i] at hu
    apply (limit_skips_chain (shifted_chain h S i) (starting_image S i) hu _).elim
    rw [← he,← tail_image h S i 0]
    exact mem_image_of_mem _ hc

end LeanLibrary.Tuning

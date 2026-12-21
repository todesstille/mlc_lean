module

public import LeanLibrary.ComplexDynamics.Tuning.Successive

/-! Closed tails, limits of components, and composition for infinite satellite addresses. -/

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

variable {k : ℕ}

/-- Union of closed components, including the one with index j. -/
def chainFrom (B : ℕ → Set ℂ) (j : ℕ) := ⋃ n ≥ j, closure (B n)

/-- Accumulation set along this address, defined by the components
themselves. No identification with a wake intersection is assumed. -/
def addressLimit (B : ℕ → Set ℂ) := ⋂ j, closure (chainFrom B j)

theorem chain_anti (B : ℕ → Set ℂ) : Antitone (chainFrom B) := by
  intro i j hij c hc
  obtain ⟨n,hn,hc⟩ := mem_iUnion₂.mp hc
  exact mem_iUnion₂.mpr ⟨n,hij.trans hn,hc⟩

theorem chain_succ (B : ℕ → Set ℂ) (i : ℕ) :
    chainFrom B (i+1) = ⋃ j ≥ i, closure (B (j+1)) := by
  ext c
  simp only [chainFrom,mem_iUnion₂]
  constructor
  · rintro ⟨_|j,h,hc⟩
    · omega
    exact ⟨j,Nat.le_of_succ_le_succ h,hc⟩
  · rintro ⟨j,h,hc⟩
    exact ⟨j+1,Nat.succ_le_succ h,hc⟩

theorem chain_capture (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    closure (chainFrom B (i+1)) ⊆ levelLocus S i := by
  rw [chain_succ]
  apply closure_minimal _ (return_locus_compact (S i).data.wake).1.isClosed
  intro c hc
  obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hc
  exact level_nesting h S hj (level_capture S j hc)

theorem chain_compact (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    IsCompact (closure (chainFrom B (i+1))) :=
  (return_locus_compact (S i).data.wake).1.of_isClosed_subset isClosed_closure (chain_capture h S i)

theorem chain_map (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hij : i ≤ j) :
    ContinuousOn (levelMap S i) (closure (chainFrom B (j+1))) := by
  apply ContinuousOn.mono _ (closure_mono (chain_anti B (Nat.succ_le_succ hij)))
  rw [chain_succ]
  exact chain_continuous h S i

abbrev imageChain (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :=
  fun k => levelMap S i '' B (i+k+1)

theorem tail_image (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i k : ℕ) :
    levelMap S i '' chainFrom B (i+k+1) = chainFrom (imageChain S i) k := by
  rw [chain_succ]
  ext c
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    refine mem_iUnion₂.mpr ⟨l,by omega,?_⟩
    rw [imageChain,← (component_image h S (Nat.le_add_right i l)).2.1]
    exact mem_image_of_mem _ hx
  · intro hc
    obtain ⟨l,hl,hy⟩ := mem_iUnion₂.mp hc
    rw [imageChain,← (component_image h S (Nat.le_add_right i l)).2.1] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,mem_iUnion₂.mpr ⟨i+l,by omega,hx⟩,rfl⟩

theorem closed_tail_image (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i k : ℕ) :
    levelMap S i '' closure (chainFrom B (i+k+1)) = closure (chainFrom (imageChain S i) k) := by
  rw [← tail_image h S]
  have hc := chain_map h S (Nat.le_add_right i k)
  exact Subset.antisymm hc.image_closure (closure_minimal (image_mono subset_closure)
    ((chain_compact h S (i+k)).image_of_continuousOn hc).isClosed)

/-- Every accumulation point in the shifted chain has a preimage in the
original accumulation set. Compactness is applied to nested fibers, not
to an assumed convergent sequence of centers. -/
theorem address_image (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    levelMap S i '' addressLimit B = addressLimit (imageChain S i) := by
  ext d
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine mem_iInter.mpr fun k => ?_
    rw [← closed_tail_image h S]
    exact mem_image_of_mem _ (mem_iInter.mp hx _)
  · intro hd
    let A := fun k => closure (chainFrom B (i+k+1)) ∩ levelMap S i ⁻¹' {d}
    have hc (k : ℕ) : IsClosed (A k) :=
      (chain_map h S (Nat.le_add_right i k)).preimage_isClosed_of_isClosed
        isClosed_closure isClosed_singleton
    have hn (k : ℕ) : (A k).Nonempty := by
      have hy : d ∈ closure (chainFrom (imageChain S i) k) := mem_iInter.mp hd k
      rw [← closed_tail_image h S] at hy
      obtain ⟨x,hx,he⟩ := hy
      exact ⟨x,hx,he⟩
    have ha (k : ℕ) : A (k+1) ⊆ A k :=
      inter_subset_inter_left _ (closure_mono (chain_anti B (Nat.le_succ (i+k+1))))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A ha hn ((chain_compact h S i).of_isClosed_subset (hc 0) inter_subset_left) hc
    exact ⟨x,mem_iInter.mpr fun j =>
      closure_mono (chain_anti B (show j ≤ i+j+1 by omega)) (mem_iInter.mp hx j).1,
      (mem_iInter.mp hx 0).2⟩

/-- Composition extends across the closure of the entire remaining
chain. This includes every possible limit, without any shrinking input. -/
theorem successive_closed (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (T : ShiftSectors S i) (k : ℕ) :
    EqOn (levelMap T k ∘ levelMap S i) (levelMap S (i+k+1))
      (closure (chainFrom B (i+k+1+1))) := by
  have he : EqOn (levelMap T k ∘ levelMap S i) (levelMap S (i+k+1))
      (chainFrom B (i+k+1+1)) := by
    rw [chain_succ]
    intro c hc
    obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hc
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact successive_component h S T k l hc
  have hm : MapsTo (levelMap S i) (closure (chainFrom B (i+k+1+1)))
      (closure (chainFrom (imageChain S i) (k+1))) := by
    rw [← closed_tail_image h S]
    exact mapsTo_image _ _
  exact he.of_subset_closure
    ((chain_map (shifted_chain h S i) T le_rfl).comp (chain_map h S (by omega)) hm)
    (chain_map h S le_rfl) subset_closure Subset.rfl

end LeanLibrary.Tuning

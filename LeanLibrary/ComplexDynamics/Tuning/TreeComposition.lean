module

public import LeanLibrary.ComplexDynamics.Tuning.TreeMap

/-! Composition of tuning on the complete tree of finite satellite descendants. -/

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

theorem TreeGraph.target (hg : TreeGraph n J c d) : d ∈ satelliteTree 1 mainCardioid := by
  obtain ⟨_,_,_,_,h,S,i,_,_,hc,hg⟩ := hg
  refine ⟨_,_,_,_,shifted_chain h S i,Nat.div_self (all_positive h _),starting_image S i,?_⟩
  rw [← tail_image h S i 0]
  exact ⟨c,hc,(levelMap_iff (chain_capture h S i (subset_closure hc))).mpr hg⟩

theorem TreeGraph.source (hg : TreeGraph n J c d) : c ∈ satelliteTree n J := by
  obtain ⟨_,_,_,_,h,S,i,hp,hb,hc,_⟩ := hg
  refine ⟨_,_,_,_,original_tail h i,hp,hb,?_⟩
  rw [chain_succ] at hc
  obtain ⟨l,hl,hc⟩ := mem_iUnion₂.mp hc
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact mem_iUnion₂.mpr ⟨k,Nat.zero_le k,hc⟩

/-- A point in any satellite continuation of a component can be
presented by a chain that keeps a prescribed prefix ending there. -/
theorem graft_tail (h : SatelliteChain p B θ roots) (j : ℕ)
    (hc : c ∈ satelliteTree (p j) (B j)) :
    ∃ q D a r, SatelliteChain q D a r ∧
      (∀ k ≤ j, q k = p k ∧ D k = B k) ∧ c ∈ chainFrom D j := by
  induction j generalizing p B θ roots with
  | zero =>
    obtain ⟨_,_,_,_,g,hp,hb,hc⟩ := hc
    exact ⟨_,_,_,_,g,fun k hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; exact ⟨hp,hb⟩,hc⟩
  | succ j ih =>
    obtain ⟨q,D,a,r,g,he,hx⟩ := ih (original_tail h 0) (by simpa using hc)
    simp only [Nat.zero_add] at he
    obtain ⟨hq,hD⟩ := he 0 (Nat.zero_le _)
    have hs := h.attaches 0
    rw [← hD] at hs
    have hu := prepend_chain g h.start (h.large 0) h.initial (hq.trans (h.periods 0)) hs
    refine ⟨_,_,_,_,hu,?_,?_⟩
    · rintro (_|k) hk
      · exact ⟨rfl,rfl⟩
      exact he k (Nat.le_of_succ_le_succ hk)
    · rw [chain_succ]
      exact hx

/-- The suffix after cutting at i starts on the main cardioid. Its
component k+1 prescribes the second tuning. The point being tuned
may lie on any satellite branch, independently of the two prefixes. -/
theorem tree_factor (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i k : ℕ)
    (hg : TreeGraph (p (i+k+1+1)) (B (i+k+1+1)) c d) :
    ∃ b, TreeGraph (reducedPeriod p i (i+k+1)) (levelMap S i '' B (i+k+1+1)) b d ∧
      TreeGraph (p (i+1)) (B (i+1)) c b := by
  obtain ⟨q,D,a,r,g,he,hc⟩ := graft_tail h _ hg.source
  obtain ⟨T⟩ := tower_exists g
  obtain ⟨U⟩ := tower_exists (shifted_chain g T i)
  obtain ⟨hp,hb⟩ := he (i+1) (by omega)
  obtain ⟨hp',hb'⟩ := he (i+k+1+1) le_rfl
  obtain ⟨hq,hD⟩ := (branches_iff g h T S hp hb (show i ≤ i+k+1 by omega)
    (show i ≤ i+k+1 by omega)).mp ⟨hp',hb'⟩
  have hx := chain_anti D (show i+1 ≤ i+k+1+1 by omega) hc
  have ht := levelMap_spec (chain_capture g T (i+k+1) (subset_closure hc))
  have hd := (show TreeGraph (p (i+k+1+1)) (B (i+k+1+1)) c (levelMap T (i+k+1) c) from
    ⟨q,D,a,r,g,T,_,hp',hb',hc,ht⟩).unique hg
  have hu : levelMap T i c ∈ chainFrom (imageChain T i) (k+1) := by
    rw [← tail_image g T]
    exact mem_image_of_mem _ hc
  refine ⟨levelMap T i c,⟨_,_,_,_,shifted_chain g T i,U,k,hq,hD,hu,?_⟩,
    q,D,a,r,g,T,i,hp,hb,hx,levelMap_spec (chain_capture g T i (subset_closure hx))⟩
  exact (levelMap_iff (chain_capture (shifted_chain g T i) U k (subset_closure hu))).mp
    ((successive_closed g T U k (subset_closure hc)).trans hd)

/-- Exact composition of the tree bijections. Both relations on the
right are single-valued in both directions. -/
theorem tree_composition (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i k : ℕ) (c d : ℂ) :
    TreeGraph (p (i+k+1+1)) (B (i+k+1+1)) c d ↔
    ∃ b, TreeGraph (reducedPeriod p i (i+k+1)) (levelMap S i '' B (i+k+1+1)) b d ∧
      TreeGraph (p (i+1)) (B (i+1)) c b := by
  refine ⟨tree_factor h S i k,?_⟩
  rintro ⟨b,hb,hc⟩
  obtain ⟨x,_,hx⟩ := tree_backward h (i+k+1) hb.target
  obtain ⟨u,hu,hy⟩ := tree_factor h S i k hx
  obtain rfl := hu.injective hb
  exact hy.injective hc ▸ hx

end LeanLibrary.Tuning

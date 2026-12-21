module

public import LeanLibrary.ComplexDynamics.Tuning.Tree

/-! Straightening on the full tree of finite satellite descendants. -/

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

/-- The seed and its descendants by arbitrary finite sequences of
rational satellite attachments. Each component includes its boundary. -/
def satelliteTree (n : ℕ) (J : Set ℂ) : Set ℂ :=
  {c | ∃ p B θ r, SatelliteChain p B θ r ∧ p 0 = n ∧ B 0 = J ∧ c ∈ chainFrom B 0}

/-- The seed itself must have a satellite presentation. Choices of
its parent, sector data and the continuation are existential. -/
def TreeGraph (n : ℕ) (J : Set ℂ) (c d : ℂ) : Prop :=
  ∃ p B θ r, SatelliteChain p B θ r ∧ ∃ (S : ∀ i, LevelSector p B θ r i) (i : ℕ),
    p (i+1) = n ∧ B (i+1) = J ∧ c ∈ chainFrom B (i+1) ∧ LevelGraph S i c d

theorem TreeGraph.unique (h : TreeGraph n J c d) (h' : TreeGraph n J c w) : d = w := by
  obtain ⟨_,_,_,_,g,_,_,hp,hb,hc,hg⟩ := h
  obtain ⟨_,_,_,_,g',_,_,hp',hb',hw,hg'⟩ := h'
  exact tree_consistent g g' (hp.trans hp'.symm) (hb.trans hb'.symm) hc hw hg hg'

theorem TreeGraph.injective (h : TreeGraph n J c d) (h' : TreeGraph n J w d) : c = w := by
  obtain ⟨_,_,_,_,g,_,_,hp,hb,hc,hg⟩ := h
  obtain ⟨_,_,_,_,g',_,_,hp',hb',hw,hg'⟩ := h'
  exact tree_injective g g' (hp.trans hp'.symm) (hb.trans hb'.symm) hc hw hg hg'

/-- Prepend an actual attachment, preserving the entire continuation. -/
def prepend {X : Type} (x : X) (u : ℕ → X) : ℕ → X
  | 0 => x
  | k+1 => u k

theorem prepend_chain {q : ℕ} {D : Set ℂ} {a : ℚ} (h : SatelliteChain p B θ roots)
    (hq : 0 < q) (ha : 1 < a.den) (hd : IsHypComponent q D) (he : p 0 = q * a.den)
    (hs : Step q a.den D a (B 0,w)) :
    SatelliteChain (prepend q p) (prepend D B) (prepend a θ) (prepend w roots) :=
  ⟨hq,hd,(by rintro (_|k); exact ha; exact h.large k),
    (by rintro (_|k); exact he; exact h.periods k),
    (by rintro (_|k); exact hs; exact h.attaches k)⟩

theorem tree_forward (h : SatelliteChain p B θ roots) (i : ℕ)
    (hc : c ∈ satelliteTree (p (i+1)) (B (i+1))) :
    ∃ d ∈ satelliteTree 1 mainCardioid, TreeGraph (p (i+1)) (B (i+1)) c d := by
  obtain ⟨q,D,a,r,g,hq,hD,hc⟩ := hc
  have hs := h.attaches i
  rw [← hD] at hs
  have he := prepend_chain g (all_positive h i) (h.large i)
    ((component_iff (locus_eq _)).mpr (chain_component h i)) (hq.trans (h.periods i)) hs
  obtain ⟨T⟩ := tower_exists he
  have hx : c ∈ chainFrom (prepend (B i) D) (0+1) := by
    rw [chain_succ]
    exact hc
  refine ⟨levelMap T 0 c,⟨_,_,_,_,shifted_chain he T 0,Nat.div_self (all_positive he _),
    starting_image T 0,?_⟩,_,_,_,_,he,T,0,hq,hD,hx,
    levelMap_spec (chain_capture he T 0 (subset_closure hx))⟩
  rw [← tail_image he T 0 0]
  exact mem_image_of_mem _ hx

theorem tree_backward (h : SatelliteChain p B θ roots) (i : ℕ)
    (hd : d ∈ satelliteTree 1 mainCardioid) :
    ∃ c ∈ satelliteTree (p (i+1)) (B (i+1)), TreeGraph (p (i+1)) (B (i+1)) c d := by
  obtain ⟨q,D,a,r,g,hq,hD,hd⟩ := hd
  let m := fun k => p (i+1) * q k
  have hm : m 0 = p (i+1) := by simp [m,hq]
  have hp (k : ℕ) : 0 < m k := Nat.mul_pos (all_positive h _) (all_positive g _)
  have hc : IsHypComponent (m 0) (B (i+1)) := by
    rw [hm]
    exact (component_iff (locus_eq _)).mpr (chain_component h _)
  have he (k : ℕ) : m (k+1) = m k * (a k).den := by simp only [m,g.periods k,Nat.mul_assoc]
  obtain ⟨E,s,hE,hs⟩ := LeanLibrary.RationalSatelliteChains.choose_steps hc he
    (fun k _ h => rational_step (hp k) (g.large k) h)
  have hh : SatelliteChain m E a s := ⟨hp 0,hE.symm ▸ hc,g.large,he,hs⟩
  have ht := h.attaches i
  rw [← hE] at ht
  have hu := prepend_chain hh (all_positive h i) (h.large i)
    ((component_iff (locus_eq _)).mpr (chain_component h i)) (hm.trans (h.periods i)) ht
  obtain ⟨T⟩ := tower_exists hu
  have him : imageChain T 0 = D := by
    funext l
    exact (address_unique (shifted_chain hu T 0) g
      ((Nat.div_self (all_positive hu 1)).trans hq.symm)
      ((starting_image T 0).trans hD.symm) (fun j => by simp [prepend]) l).2
  rw [← him,← tail_image hu T 0 0] at hd
  obtain ⟨c,hc,rfl⟩ := hd
  refine ⟨c,⟨m,E,a,s,hh,hm,hE,?_⟩,_,_,_,_,hu,T,0,hm,hE,hc,
    levelMap_spec (chain_capture hu T 0 (subset_closure hc))⟩
  rw [chain_succ] at hc
  exact hc

/-- A bijection, without a continuity assertion across different
addresses. The source includes the entire closed main cardioid. -/
theorem tree_tuning (h : SatelliteChain p B θ roots) (i : ℕ) :
    ∃ T : satelliteTree 1 mainCardioid ≃ satelliteTree (p (i+1)) (B (i+1)),
      ∀ d c, T d = c ↔ TreeGraph (p (i+1)) (B (i+1)) c d := by
  let A := satelliteTree 1 mainCardioid
  let C := satelliteTree (p (i+1)) (B (i+1))
  have hg (d : A) : ∃ c : C, TreeGraph (p (i+1)) (B (i+1)) c d := by
    obtain ⟨c,hc,hg⟩ := tree_backward h i d.property
    exact ⟨⟨c,hc⟩,hg⟩
  choose T hT using hg
  have hi : Injective T := by
    intro d e he
    have hu := hT d
    rw [he] at hu
    exact Subtype.ext (hu.unique (hT e))
  have hs : Surjective T := by
    intro c
    obtain ⟨d,hd,hg⟩ := tree_forward h i c.property
    exact ⟨⟨d,hd⟩,Subtype.ext ((hT ⟨d,hd⟩).injective hg)⟩
  refine ⟨Equiv.ofBijective T ⟨hi,hs⟩,?_⟩
  intro d c
  change T d = c ↔ _
  exact ⟨fun he => he ▸ hT d,fun hg => Subtype.ext ((hT d).injective hg)⟩

end LeanLibrary.Tuning

module

public import LeanLibrary.ComplexDynamics.Tuning.OffRoot

/-! Gluing at the first root along a satellite chain, including all accumulation points. -/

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

/-- Ambient representative for use with images and closures. Its value
outside the level locus is arbitrary and will never enter the graph. -/
def levelMap (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (c : ℂ) : ℂ := by
  classical
  exact if hc : c ∈ levelLocus S i then (parameter (S i).data.wake ⟨c,hc⟩ : ℂ) else 0

theorem levelMap_iff (hc : c ∈ levelLocus S i) :
    levelMap S i c = d ↔ LevelGraph S i c d := by
  rw [levelMap, dite_eq_left hc]
  exact parameter_iff (S i).data.wake ⟨c,hc⟩

theorem levelMap_spec (hc : c ∈ levelLocus S i) :
    LevelGraph S i c (levelMap S i c) := (levelMap_iff hc).mp rfl

theorem levelMap_off_root (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    ContinuousOn (levelMap S i) (levelLocus S i \ {roots i}) := by
  rintro c ⟨hc,hn⟩
  apply ContinuousWithinAt.mono _ Set.sdiff_subset
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hc]
  have he : (levelLocus S i).domRestrict (levelMap S i) =
      fun x : levelLocus S i => (parameter (S i).data.wake x : ℂ) :=
    funext fun x => (levelMap_iff x.property).mpr (parameter_spec (S i).data.wake x)
  rw [he]
  exact continuous_subtype_val.continuousAt.comp (continuous_off_root (S i).data.wake _ hn)

theorem chain_gluing (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    ContinuousOn (levelMap S i) (closure (B (i+1)) ∪ levelLocus S (i+1)) := by
  apply ContinuousOn.union_of_isClosed _ _ isClosed_closure
    (return_locus_compact (S (i+1)).data.wake).1.isClosed
  · obtain ⟨T,⟨he,_⟩,_⟩ := satellite_tuning h S i
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closure (B (i+1))).domRestrict (levelMap S i) =
        fun x => (T.symm x : ℂ) := funext fun x =>
      (levelMap_iff (level_capture S i x.property)).mpr ((he x _).mpr rfl)
    rw [heq]
    exact continuous_subtype_val.comp T.symm.continuous
  · exact (levelMap_off_root S i).mono fun _ hc => earlier_level h hc (Nat.lt_succ_self i)

theorem chain_continuous (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    ContinuousOn (levelMap S i) (closure (⋃ j ≥ i, closure (B (j+1)))) := by
  apply (chain_gluing h S i).mono
  apply closure_minimal _ (isClosed_closure.union
    (return_locus_compact (S (i+1)).data.wake).1.isClosed)
  intro c hc
  obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hc
  rcases hj.eq_or_lt with rfl | hj
  · exact Or.inl hc
  · exact Or.inr (level_nesting h S hj (level_capture S j hc))

theorem component_continuous (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hij : i ≤ j) :
    ContinuousOn (levelMap S i) (closure (B (j+1))) :=
  (chain_continuous h S i).mono fun _ hc => subset_closure (mem_iUnion₂.mpr ⟨j,hij,hc⟩)

end LeanLibrary.Tuning

module

public import LeanLibrary.ComplexDynamics.Tuning.FullTuning
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-! Orbit definition of the image and exact transport of tower intersections. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.SatelliteNesting
open Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}


variable {α β : ℝ} {w : ℂ} {m : ℕ}

open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits

/-- The embedding for a witness of a characteristic gap. Its image is
the bounded-orbit test in the closed return sector, with the root adjoined. -/
theorem orbit_tuning (hw : WakeData α β m w) :
    ∃ P : Root, P.point = w ∧ P.time = m+1 ∧ IsClosedEmbedding P.onM ∧
      range (fun y => (P.onM y : ℂ)) = portraitLocus α β m w ∧
      ∀ (y : mandelbrotSet) (x : ℂ), (P.onM y : ℂ) = x ↔ StraightensTo α β m w x y := by
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  refine ⟨P,rfl,rfl,P.closedEmbedding_onM,?_,fun y x =>
    (P.onM_iff y x).trans (P.wake_action hw)⟩
  exact P.range_onM.trans ((P.locus_eq hw).trans (portrait_locus_eq hw).symm)

theorem Root.product_copy (P Q : Root) :
    (P.tune Q).locus = {x | ∃ d : mandelbrotSet, (d:ℂ) ∈ Q.locus ∧ (P.onM d : ℂ) = x} := by
  rw [← (P.tune Q).range_onM,P.onM_comp]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨Q.onM y,⟨y,y.property,Q.onM_spec y⟩,rfl⟩
  rintro ⟨d,⟨y,hy,he⟩,rfl⟩
  have hh : Q.onM ⟨y,hy⟩ = d := Subtype.ext ((Q.onM_iff _ _).mpr he)
  exact ⟨⟨y,hy⟩,congrArg (fun z => (P.onM z : ℂ)) hh⟩

variable {p : ℕ → ℕ} {C : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

/-- For an arbitrary satellite chain, the same fixed straightening is
a homeomorphism of the two intersections, including in the absence
of shrinking. Its inverse is the global tuning embedding. -/
theorem tower_limit_homeomorphism (h : SatelliteChain p C θ roots)
    (S : ∀ i, LevelSector p C θ roots i) (i : ℕ) (T : ShiftSectors S i) :
    ∃ e : ↥(⋂ j, levelLocus S j) ≃ₜ ↥(⋂ k, levelLocus T k),
      (∀ z, (e z : ℂ) = levelMap S i z) ∧
      ∀ y, (towerRoot S i).Acts (e.symm y) y := by
  let A := ⋂ j, levelLocus S j
  let B := ⋂ k, levelLocus T k
  have hi : A ⊆ levelLocus S i := iInter_subset _ i
  have hc : IsClosed A :=
    isClosed_iInter fun j => (return_locus_compact (S j).data.wake).1.isClosed
  have hk : IsCompact A := (return_locus_compact (S i).data.wake).1.of_isClosed_subset hc hi
  have hm : levelMap S i '' A = B := whole_limit_image h S i T
  let F : A → B := fun z => ⟨levelMap S i z,hm ▸ mem_image_of_mem _ z.property⟩
  have hs (z : A) : (towerRoot S i).Acts z (F z) :=
    ((towerRoot S i).wake_action (S i).data.wake).mpr (levelMap_spec (hi z.property))
  have hb : Bijective F := by
    constructor
    · intro a b he
      have hd := (levelMap_spec (hi a.property)).target (S i).data.wake
      exact Subtype.ext (((towerRoot S i).unique_preimage hd).unique (hs a)
        (show (towerRoot S i).Acts b (F a) from he.symm ▸ hs b))
    intro y
    have hy : (y:ℂ) ∈ levelMap S i '' A := by rw [hm]; exact y.property
    obtain ⟨z,hz,hzy⟩ := hy
    exact ⟨⟨z,hz⟩,Subtype.ext hzy⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp ((continuous_level S i).mono hi)).subtype_mk _
  let _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp hk
  let e := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ hb) hF
  refine ⟨e,fun _ => rfl,fun y => ?_⟩
  have hh : (towerRoot S i).Acts (e.symm y) (e (e.symm y)) := hs _
  rwa [e.apply_symm_apply] at hh

end LeanLibrary.Tuning

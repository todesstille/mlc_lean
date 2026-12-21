module

public import LeanLibrary.ComplexDynamics.SatelliteShrinking.Envelope

/-! SatelliteShrinking — Conclusion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteShrinking

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion

open LeanLibrary.CompactSides

def Conclusion (P : Plane) :=
  Shrinks P.sectors ∧
  (∃ c, (⋂ i, levelLocus P.sectors i) = {c} ∧ ConnectedAtPoint mandelbrotSet c) ∧
  ∀ W : Root, let X := fun k => (W.tune (towerRoot P.sectors k)).locus
              Tendsto (fun k => diam (X k)) atTop (𝓝 0) ∧
                ∃ c, (⋂ k, X k) = {c} ∧ ConnectedAtPoint mandelbrotSet c

/-- An arbitrary preliminary tuning can be primitive. In particular no
uniform continuity modulus as a function of its period is needed. -/
theorem preliminary (g : Shrinks P.sectors) : Conclusion P := by
  have hl := local_conclusion P.main.2 g
  refine ⟨g,hl,?_⟩
  intro W
  dsimp only
  have hd := (Root.product_shrinking (l := atTop) W (towerRoot P.sectors)).mpr
    (by simpa only [tower_locus,Shrinks] using g)
  refine ⟨hd,?_⟩
  by_cases hw : W = Root.cusp
  · simpa only [hw,Root.cusp_tune,tower_locus] using hl
  apply local_of_shrinking_copies _ _ hd
  · intro i
    let F := Root.frame (Root.nonunit_tune hw (towerRoot P.sectors i))
    exact ⟨_,_,_,_,F.wake,((W.tune (towerRoot P.sectors i)).locus_eq F.wake).trans
      (LeanLibrary.MilnorGeometry.portrait_locus_eq F.wake).symm⟩
  · intro i j hij
    simp only [Root.product_copy,tower_locus]
    rintro x ⟨y,hy,hx⟩
    exact ⟨y,level_nesting P.main.2 P.sectors hij hy,hx⟩

theorem on_tail (s : Supply A) (b : ℕ) (u : UnitTail (P.drop b))
    (g : Grows (P.drop b)) (h : Compatible (P.drop b) A.δ) : Conclusion P :=
  preliminary ((P.shrink_drop b).mpr (from_compatible s u g h))

theorem general (s : Supply A) (hs : ∀ d ≥ 3, Start d)
    (b : ℕ) (u : UnitTail (P.drop b)) (g : Grows (P.drop b))
    (h : ∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) A.δ d) : Conclusion P := by
  apply on_tail s b u g
  intro m
  obtain ⟨d,hd,ht⟩ := h (m+3)
  exact ⟨d,by omega,hs d (by omega),ht⟩

/-- A cofinal set of start depths suffices under the running maximum
hypothesis. There is no separate divergence assumption here. -/
theorem envelope (s : Supply A) (hs : ∀ m : ℕ, ∃ d ≥ m, Start d)
    (b : ℕ) (u : UnitTail (P.drop b)) (h : Envelope (P.drop b)) : Conclusion P := by
  apply on_tail s b u h.grows
  intro m
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h.tests A.δ_pos)
  obtain ⟨d,hd,ht⟩ := hs (m+k)
  exact ⟨d,by omega,ht,hk d (by omega)⟩

end LeanLibrary.SatelliteShrinking

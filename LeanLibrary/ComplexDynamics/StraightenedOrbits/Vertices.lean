module

public import LeanLibrary.ComplexDynamics.StraightenedOrbits.Matching

/-! StraightenedOrbits — Vertices. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StraightenedOrbits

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
variable {n k b d : ℕ}

open LeanLibrary.SatellitePlanes

open LeanLibrary.DynamicalRays LeanLibrary.Surgery LeanLibrary.CanonicalRays
open LeanLibrary.MarkedStraightening
variable {P A : Plane} {c e : ℂ} {Φ Ψ : ℂ ≃ₜ ℂ}
open LeanLibrary.RationalLanding LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn

/-- The nondividing fixed point in the target plane. -/
def outer (P : Plane) (b : ℕ) (e : ℂ) := 1 - tip P b b e

theorem Chart.outer_image (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    Φ (tip P i (b-1) c) = outer P b e ∧ IsFixedPt (quadraticMap e) (outer P b e) := by
  let S := (P.drop i).sectors
  let T : ShiftSectors S (b-i-1) := (tower_exists (shifted_chain (P.drop i).main.2 S _)).some
  have ht := level_nesting (P.drop i).main.2 S (show b-i-1+1 ≤ n-i by omega) hc
  have g := (chart_iff hi).mp h
  obtain ⟨_,he,_,_,ha,_⟩ := fixed_marks (P.drop i).main.2 T ht g
  rw [← he,show b-i-1+1 = b-i by omega] at ha
  have ht' := (h.matching hc hi le_rfl hb).2
  unfold tip at ht'
  rw [ht'] at ha
  obtain ⟨hl,hn⟩ := off_root hc hi hb
  have ho := (old_vertex hl hn g.topological).2.2.2.1
  have ho' : Φ (tip P i (b-1) c) = outer P b e := by
    rw [tip,show b-1-i = b-i-1 by omega,outer]
    exact eq_sub_of_add_eq ha
  refine ⟨ho',?_⟩
  rw [← ho',tip,show b-1-i = b-i-1 by omega]
  exact ho

theorem Chart.inner_image (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) {y : ℂ} {U D V : Set ℂ}
    (G : LeanLibrary.MilnorGeometry.Geometry c ((P.drop i).sectors (b-i-1)).a
      ((P.drop i).sectors (b-i-1)).b ((P.drop i).sectors (b-i-1)).m
      (((P.drop i).sectors (b-i-1)).f c) y U D V) :
    Φ y = -outer P b e := by
  have hy : y ∈ frontier U ∩ trapped c (((P.drop i).sectors (b-i-1)).m+1) U := by
    rw [G.four_rays.2.2.2]
    exact mem_insert_of_mem _ (mem_singleton y)
  obtain ⟨ho,hf⟩ := h.outer_image hc hi hb
  rw [tip,show b-1-i = b-i-1 by omega] at ho
  obtain ⟨_,_,hd,he,_⟩ := G.finite_block
  obtain ⟨_,_,hs,ht⟩ := ((chart_iff hi).mp h).topological.conjugates
  rw [value_eq G] at hs
  have hz := ht y (hs hy.2)
  rw [((P.drop i).sectors (b-i-1)).length,he,ho] at hz
  have hn : Φ y ≠ outer P b e := by rw [← ho]; exact Φ.injective.ne hd
  have hh := hz.symm.trans hf.eq.symm
  unfold quadraticMap at hh
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show (Φ y - outer P b e) * (Φ y + outer P b e) = 0 by
    linear_combination hh)).resolve_left (sub_ne_zero.mpr hn)

end LeanLibrary.StraightenedOrbits

module

public import LeanLibrary.ComplexDynamics.CubicSeam.Edges

/-! Exact boundary identifications on the slit model domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

def Pairing (u : ℂ) (i k : Label) : Prop :=
  (u.im^2 ≤ 4/27 ∧ (i = .a ∧ k = .a ∨ i = .b ∧ k = .c)) ∨
  (4/27 ≤ u.im^2 ∧ (i = .a ∧ k = .c ∨ i = .b ∧ k = .a))

theorem boundary_pairs (hs : Sign s) (hr : u.re = 0) (hi : s.re*u.im < 0)
    (i k : Label) (hl : 1 + value s i u ∈ slitPlane) (ht : 1 + value s k (-u) ∈ slitPlane) :
    value s i u = value s k (-u) ↔ Pairing u i k := by
  have hn : u ≠ 0 := by intro h;rw [h,zero_im,mul_zero] at hi;exact lt_irrefl _ hi
  have hv : u ∈ half := hr.ge
  have hc : value s .a u = value s .b u ↔ u.im^2 = 4/27 := by
    simp [CubicClosure.same hs hv hn,critical_boundary hr,hi]
  have hli : i ≠ .c := by intro h;subst i;exact (unused hs hr hi).1 hl
  have htk : k ≠ .b := by intro h;subst k;exact (unused hs hr hi).2 ht
  rcases le_total (u.im^2) (4/27) with hh|hh
  · obtain ⟨ha,hb⟩ := inner_gluing s hr hh
    have he : 4/27 ≤ u.im^2 ↔ u.im^2 = 4/27 := ⟨le_antisymm hh,fun h => h.ge⟩
    cases i <;> cases k <;> try contradiction
    all_goals simp [Pairing,← ha,← hb,hc,he,hh]
    rw [eq_comm,hc]
  · obtain ⟨ha,hb⟩ := outer_gluing hs hr hi hh
    have he : u.im^2 ≤ 4/27 ↔ u.im^2 = 4/27 := ⟨fun h => le_antisymm h hh,fun h => h.le⟩
    cases i <;> cases k <;> try contradiction
    all_goals simp [Pairing,← ha,← hb,hc,he,hh]
    rw [eq_comm,hc]

end LeanLibrary.CubicSeam

module

public import LeanLibrary.ComplexDynamics.AlignedReturn.Time

public import LeanLibrary.ComplexDynamics.CylinderProjection.Period

/-! Project an injective repelling coordinate, recording both directions of the integer shift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AlignedReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalEdge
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

open LeanLibrary.RepellingFatou LeanLibrary.CylinderProjection LeanLibrary.LogarithmicRotation

variable {Ψ : ℂ → ℂ}

/-- Both orientations of the standard exponential projection. -/
def cylinder (s z : ℂ) : ℂ := CylinderProjection.factor (-s) z

theorem cylinder_eq (hs : Sign s) : cylinder s z = cylinder s w ↔
    (∃ n : ℕ, z = w - n) ∨ (∃ n : ℕ, w = z - n) := by
  have hh (v u : ℂ) : CylinderProjection.factor 1 v = CylinderProjection.factor 1 u ↔
      (∃ n : ℕ, v = u - n) ∨ (∃ n : ℕ, u = v - n) := by
    rw [factor_eq one_ne_zero]
    simp only [div_one]
    constructor
    · rintro ⟨n,h⟩
      rcases le_total 0 n with hn|hn
      · right;refine ⟨n.natAbs,?_⟩
        rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn,h];ring
      · left;refine ⟨(-n).natAbs,?_⟩
        rw [← Int.cast_natCast,Int.natAbs_of_nonneg (neg_nonneg.mpr hn),Int.cast_neg,h];ring
    · rintro (⟨n,h⟩|⟨n,h⟩)
      · exact ⟨-(n : ℤ),by rw [Int.cast_neg,Int.cast_natCast,h];ring⟩
      · exact ⟨(n : ℤ),by rw [Int.cast_natCast,h];ring⟩
  rcases hs with rfl|rfl
  · rw [cylinder,cylinder,← hh,factor_eq (neg_ne_zero.mpr one_ne_zero),factor_eq one_ne_zero]
    simp only [div_neg,div_one]
    exact ⟨fun ⟨n,h⟩ => ⟨-n,by simpa using h⟩,fun ⟨n,h⟩ => ⟨-n,by simpa using h⟩⟩
  · rw [cylinder,cylinder,neg_neg,hh]

theorem cylinder_return (hs : Sign s) (hg : Branch f S g) (hr : Repelling f g Ψ)
    (hu : u ∈ X) (hv : v ∈ X) :
    cylinder s (Ψ u) = cylinder s (Ψ v) ↔
      (∃ n : ℕ, u = g^[n] v) ∨ (∃ n : ℕ, v = g^[n] u) := by
  have e {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) (n : ℕ) :
      Ψ x = Ψ y - n ↔ x = g^[n] y := by
    rw [← hr.iter hg hy n]
    exact ⟨fun h => hr.inj hx (hg.maps.iterate n hy) h,congrArg _⟩
  simp only [cylinder_eq hs,e hu hv,e hv hu]

end LeanLibrary.AlignedReturn

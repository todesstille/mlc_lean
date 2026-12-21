module

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Travel

/-! The marked parabolic return as a restriction, with a choice of either end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable {a : ℂ} {i : Label}

/-- Relate the analytic normalization to all the physical lifts, before choosing
a preferred representative in the quotient. -/
structure Realizes (f : ℂ → ℂ) (S : Set ℂ) (j g G H Ψ : ℂ → ℂ)
    (s a : ℂ) (φ : ℂ → ℂ) : Prop where
  sign : Sign s
  scale : a ≠ 0
  normal : Normalized φ
  marked : ∀ i w, w ∈ cell s i → panel s i w ∈ collar →
    ∀ n : ℕ, φ (panel s i w) = cylinder s (Ψ (g^[n] (lift j g G H s i w))) / a ∧
      Travel f S (n+2) (g^[n] (lift j g G H s i w) ^ 2) (physical j w)

theorem realizes (d : Charts f S A j g G H) (hr : Repelling f g Ψ) (hs : Sign s) :
    Realizes f S j g G H Ψ s (multiplier s (shadow j g G H Ψ s))
      (chart s (shadow j g G H Ψ s)) := by
  have ha := atlas d hs hr
  have hp := ReturnOrder.positive d hs hr
  refine ⟨hs,(extension ha hp).2.2,normalized ha hp,?_⟩
  intro i w hw hz n
  refine ⟨?_,travel d hs hw n⟩
  rw [chart,filled_eq (panel_ne hs hw),ha.represent hw hz rfl,shadow,
    hr.iter d.inverse.branch (lift_mem d hs hw) n]
  exact congrArg (· / _) ((cylinder_eq hs).mpr (Or.inr ⟨n,rfl⟩))

theorem Realizes.return_eq (h : Realizes f S j g G H Ψ s a φ)
    (hw : w ∈ cell s i) (hz : panel s i w ∈ collar) (n : ℕ) :
    restriction φ (cylinder s (Ψ (g^[n] (lift j g G H s i w))) / a) =
      criticalValue * cylinder s w := by
  rw [← (h.marked i w hw hz n).1,h.normal.equation hz,panel_model h.sign i hw.1,
    mark_square h.sign]

theorem Realizes.lift_all (h : Realizes f S j g G H Ψ s a φ)
    (hx : x ∈ φ '' collar) (hn : x ≠ 0) :
    ∃ i : Label, ∃ w ∈ cell s i, φ (panel s i w) = x ∧
      restriction φ x = criticalValue * cylinder s w ∧
      ∀ n : ℕ, x = cylinder s (Ψ (g^[n] (lift j g G H s i w))) / a ∧
        Travel f S (n+2) (g^[n] (lift j g G H s i w) ^ 2) (physical j w) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hx : z ≠ 0 := by intro he;exact hn (he ▸ h.normal.map_zero)
  obtain ⟨i,w,hw,rfl⟩ := ModelCollar.covered h.sign hz hx
  exact ⟨i,w,hw,rfl,by rw [h.normal.equation hz,panel_model h.sign i hw.1,mark_square h.sign],
    h.marked _ _ hw hz⟩

theorem Realizes.critical (h : Realizes f S j g G H Ψ s a φ) :
    criticalPoint φ ∈ φ '' domainV ∧ restriction φ (criticalPoint φ) = criticalValue ∧
      deriv (restriction φ) (criticalPoint φ) = 0 ∧
      deriv (deriv (restriction φ)) (criticalPoint φ) ≠ 0 :=
  simple_critical h.normal.represents

end LeanLibrary.ParabolicReturn

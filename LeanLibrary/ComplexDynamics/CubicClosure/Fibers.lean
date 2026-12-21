module

public import LeanLibrary.ComplexDynamics.CubicClosure.Branches

/-! Complete fibres of the cubic polynomial, with the marked square-root convention. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicClosure

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

def pick (s : ℂ) : Label → ℂ → ℂ
  | .a, u => principal u
  | .b, u => other (-s) (principal u)
  | .c, u => other s (principal u)

def value (s : ℂ) (i : Label) (u : ℂ) := pick s i u ^ 2

theorem pick_cover (hs : Sign s) (i : Label) (hu : u ∈ half) :
    cover (pick s i u) = u := by
  cases i <;> simp only [pick,other_cover hs,other_cover (flip hs),(principal_spec hu).2]

theorem model_square (v : ℂ) : model (v^2) = cover v ^ 2 := by
  unfold model cover;ring

theorem value_model (hs : Sign s) (i : Label) (hu : u ∈ half) :
    model (value s i u) = u^2 := by rw [value,model_square,pick_cover hs i hu]

theorem cover_neg (v : ℂ) : cover (-v) = -cover v := by unfold cover;ring

theorem fiber (hs : Sign s) (hu : u ∈ half) :
    model z = u^2 ↔ ∃ i : Label, z = value s i u := by
  constructor
  · intro h
    obtain ⟨v,hv,hz⟩ : ∃ v, cover v = u ∧ z = v^2 := by
      have hh := model_square (Complex.sqrt z)
      rw [Complex.sq_sqrt,h] at hh
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh.symm with ha|ha
      · exact ⟨_,ha,(Complex.sq_sqrt _).symm⟩
      · exact ⟨-Complex.sqrt z,by rw [cover_neg,ha,neg_neg],by rw [neg_sq,Complex.sq_sqrt]⟩
    rw [← (principal_spec hu).2] at hv
    rcases (all_roots hs _ _).mp hv with h|h|h
    · exact ⟨.a,by rw [hz,h];rfl⟩
    · exact ⟨.c,by rw [hz,h];rfl⟩
    · exact ⟨.b,by rw [hz,h];rfl⟩
  · rintro ⟨i,rfl⟩
    exact value_model hs i hu

theorem value_eq (hs : Sign s) (hu : u ∈ half) (hn : u ≠ 0) (i k : Label) :
    value s i u = value s k u ↔ pick s i u = pick s k u := by
  rw [value,value,sq_eq_sq_iff_eq_or_eq_neg]
  refine or_iff_left ?_
  intro h
  have he := pick_cover hs i hu
  rw [h,cover_neg,pick_cover hs k hu] at he
  exact hn (by linear_combination -1/2 * he)

theorem pick_continuous (s : ℂ) (i : Label) : ContinuousOn (pick s i) half := by
  cases i with
  | a => exact principal_continuous
  | b => exact (other_analytic (-s)).continuousOn.comp principal_continuous (fun _ hu => (principal_spec hu).1)
  | c => exact (other_analytic s).continuousOn.comp principal_continuous (fun _ hu => (principal_spec hu).1)

theorem pick_analytic (s : ℂ) (i : Label) (hu : 0 < u.re) : AnalyticAt ℂ (pick s i) u := by
  have hv := (principal_spec (show u ∈ half from hu.le)).1
  cases i with
  | a => exact principal_analytic hu
  | b => exact (other_analytic (-s) _ hv).comp (principal_analytic hu)
  | c => exact (other_analytic s _ hv).comp (principal_analytic hu)

end LeanLibrary.CubicClosure
